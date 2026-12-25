(** * Formulas, polarised labelled sequents (Sections 2.1 and 2.3) *)
From HB Require Import structures.
From mathcomp Require Import all_ssreflect.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Inductive form :=
| Bot
| Atom of nat
| And of form & form
| Or of form & form
| Imp of form & form
| Box of form
| Dia of form.

Definition Neg A := Imp A Bot.

(** Formulas form a countable type (in particular equality is decidable). *)
Fixpoint form_code (A : form) : GenTree.tree nat :=
  match A with
  | Bot => GenTree.Node 0 [::]
  | Atom a => GenTree.Leaf a
  | And A B => GenTree.Node 1 [:: form_code A; form_code B]
  | Or A B => GenTree.Node 2 [:: form_code A; form_code B]
  | Imp A B => GenTree.Node 3 [:: form_code A; form_code B]
  | Box A => GenTree.Node 4 [:: form_code A]
  | Dia A => GenTree.Node 5 [:: form_code A]
  end.

Fixpoint form_decode (t : GenTree.tree nat) : option form :=
  match t with
  | GenTree.Leaf a => Some (Atom a)
  | GenTree.Node 0 [::] => Some Bot
  | GenTree.Node 1 [:: t1; t2] =>
      if (form_decode t1, form_decode t2) is (Some A, Some B) then Some (And A B) else None
  | GenTree.Node 2 [:: t1; t2] =>
      if (form_decode t1, form_decode t2) is (Some A, Some B) then Some (Or A B) else None
  | GenTree.Node 3 [:: t1; t2] =>
      if (form_decode t1, form_decode t2) is (Some A, Some B) then Some (Imp A B) else None
  | GenTree.Node 4 [:: t1] => omap Box (form_decode t1)
  | GenTree.Node 5 [:: t1] => omap Dia (form_decode t1)
  | _ => None
  end.

Lemma form_codeK : pcancel form_code form_decode.
Proof. by elim=> //= [A -> B ->|A -> B ->|A -> B ->|A ->|A ->]. Qed.

#[warnings="-redundant-canonical-projection"]
HB.instance Definition _ := Countable.copy form (pcan_type form_codeK).

(** Subformulas. *)
Fixpoint sub (A : form) : seq form :=
  A :: match A with
       | And B C | Or B C | Imp B C => sub B ++ sub C
       | Box B | Dia B => sub B
       | _ => [::]
       end.

Lemma sub_refl A : A \in sub A.
Proof. by case: A => *; rewrite inE eqxx. Qed.

Lemma sub_trans A B C : A \in sub B -> B \in sub C -> A \in sub C.
Proof.
move=> AB; have base D E : B \in D :: E -> (B \in E -> A \in E) -> D = B \/ A \in E.
  by rewrite inE => /orP[/eqP->|h] H; [left|right; apply: H].
have hd D : D = B -> A \in sub D by move=> ->.
elim: C => [|a|C IC D ID|C IC D ID|C IC D ID|C IC|C IC] /base /= H.
- by case: H => // /hd.
- by case: H => // /hd.
- by case: H => [|/hd //|]; [rewrite !mem_cat => /orP[/IC|/ID] ->; rewrite ?orbT|rewrite inE => ->; rewrite orbT].
- by case: H => [|/hd //|]; [rewrite !mem_cat => /orP[/IC|/ID] ->; rewrite ?orbT|rewrite inE => ->; rewrite orbT].
- by case: H => [|/hd //|]; [rewrite !mem_cat => /orP[/IC|/ID] ->; rewrite ?orbT|rewrite inE => ->; rewrite orbT].
- by case: H => [//|/hd //|]; rewrite inE => ->; rewrite orbT.
- by case: H => [//|/hd //|]; rewrite inE => ->; rewrite orbT.
Qed.

(** ** Sequents

  A sequent is a finite set of relational atoms [x R y], [x <= y] and polarised
  labelled formulas.  Polarity [true] is the input polarity (bullet), and
  [false] is the output polarity (circle).  Finite sets are represented by
  lists; [prov] below only depends on the underlying set
  (see [Calculus.prov_weak]). *)
Notation inp := true (only parsing).
Notation out := false (only parsing).

Inductive item :=
| RAt of nat & nat
| LAt of nat & nat
| Fm of nat & bool & form.

Definition item_code (i : item) : (nat * nat) + (nat * nat) + (nat * bool * form) :=
  match i with
  | RAt x y => inl (inl (x, y))
  | LAt x y => inl (inr (x, y))
  | Fm x b A => inr (x, b, A)
  end.
Definition item_decode (c : (nat * nat) + (nat * nat) + (nat * bool * form)) :=
  match c with
  | inl (inl (x, y)) => RAt x y
  | inl (inr (x, y)) => LAt x y
  | inr (x, b, A) => Fm x b A
  end.
Lemma item_codeK : cancel item_code item_decode.
Proof. by case. Qed.
#[warnings="-redundant-canonical-projection"]
HB.instance Definition _ := Countable.copy item (can_type item_codeK).

Definition sequent := seq item.

Definition item_labels (i : item) : seq nat :=
  match i with RAt x y | LAt x y => [:: x; y] | Fm x _ _ => [:: x] end.

(** The set of labels of a sequent (Notation 2.17). *)
Definition labels (G : sequent) : seq nat := flatten (map item_labels G).

Definition fresh (x : nat) (G : sequent) := x \notin labels G.

Lemma labelsP x (G : sequent) :
  reflect (exists2 i, i \in G & x \in item_labels i) (x \in labels G).
Proof. exact: flatten_mapP. Qed.

Lemma fresh_ne x y i (G : sequent) :
  fresh x G -> i \in G -> y \in item_labels i -> (y == x) = false.
Proof.
move=> F iG yi; apply/eqP=> E; rewrite /fresh in F; case/negP: F.
by apply/labelsP; exists i; rewrite -?E.
Qed.

(** Some fresh label. *)
Definition newlab (s : seq nat) := (foldr maxn 0 s).+1.
Lemma newlabP s x : x \in s -> x < newlab s.
Proof.
elim: s => //= y s IH; rewrite inE => /orP[/eqP->|/IH]; rewrite /newlab /= !ltnS ?leq_maxl //.
by move=> h; apply: leq_trans h (leq_maxr _ _).
Qed.
Lemma newlab_notin s : newlab s \notin s.
Proof. by apply/negP=> /newlabP; rewrite ltnn. Qed.
