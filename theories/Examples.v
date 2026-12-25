(** * Example formulas from the paper *)
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Semantics Calculus Decidability K4Decidability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Notation a := (Atom 0). Notation b := (Atom 1). Notation c := (Atom 2).
Notation d := (Atom 3). Notation e := (Atom 4).

(** ** Formula (3) of Example 2.6 is not provable: a countermodel with two
  worlds [false <= true], where all worlds are related by [R]. *)
Definition F26 := Neg (Box (And (Neg (Box a)) (Neg (Neg a)))).
Definition M26 : finmodel.
Proof.
refine (@FinModel bool (fun _ _ => true) (fun x y => x ==> y) (fun x _ => x) _ _ _ _ _).
- by case. - by do 3!case. - by do 3!case; do ?[move=> _]; exists true.
- by move=> x y z _ _; exists x; case: x. - by do 2!case.
Defined.
Example F26_not_provable : ~ prov true [:: Fm 0 out F26].
Proof.
have M4 : is4_model M26 by split.
move/(sound_finite M4)/(_ true true erefl); apply=> w u _ _; split=> [v _ h|v _ h].
  by have := h v false (implybb v) erefl.
by have := h true; case: v h => h; apply.
Qed.

(** ** Kurucz's formula (Section 4) is not provable. *)
Definition Kurucz := Neg (And (And (Box (Imp a (And (Dia b) (Dia c))))
  (Box (Neg (Neg d)))) (Box (Neg (Neg e)))).
Definition M1 : finmodel.
Proof.
refine (@FinModel unit (fun _ _ => true) (fun _ _ => true) (fun _ x => 2 < x) _ _ _ _ _) => //.
Defined.
Example Kurucz_not_provable : ~ prov true [:: Fm 0 out Kurucz].
Proof.
have M4 : is4_model M1 by split.
move/(sound_finite M4)/(_ tt tt erefl); apply; split; first split; move=> w u _ _.
- by [].
- by move=> v _ h; apply: (h tt).
- by move=> v _ h; apply: (h tt).
Qed.

(** ** The formula of Example 3.36 is not provable. *)
Definition FW := Neg (And (Box (Imp (Neg (Box b)) b)) (Neg (Box b))).
Definition M335 : finmodel.
Proof.
refine (@FinModel (option bool) (fun x y => (x == None) || (x == y))
  (fun x y => (x == y) || ((x == Some false) && (y == Some true))) (fun x _ => x != Some false) _ _ _ _ _).
- by case=> [[]|].
- by move=> x y z; case: x=> [[]|]; case: y=> [[]|]; case: z=> [[]|].
- by move=> x y z; case: x=> [[]|]; case: y=> [[]|]; case: z=> [[]|] => //= _ _; by [exists None|exists (Some true)|exists (Some false)].
- by move=> x y z; case: x=> [[]|]; case: y=> [[]|]; case: z=> [[]|] => //= _ _; by [exists None|exists (Some true)|exists (Some false)].
- by move=> x y n; case: x=> [[]|]; case: y=> [[]|].
Defined.
Example FW_not_provable : ~ prov true [:: Fm 0 out FW].
Proof.
have M4 : is4_model M335 by split=> [x|x y z]; [case: x=> [[]|]|case: x=> [[]|]; case: y=> [[]|]; case: z=> [[]|]].
move/(sound_finite M4)/(_ None None erefl); apply; split.
  case=> [[]|] // u _ _ v uv h; case: v uv h => [[]|] // uv h; exfalso.
  apply: (h (Some true) erefl) => w' u'; case: w' => [[]|] // _; by case: u' => [[]|].
by case=> [[]|] // _ h; have := h None (Some false) erefl erefl.
Qed.

(** ** The formula of Example 3.14 is not provable. The countermodel in the
  paper has 8 worlds, but two worlds are enough. *)
Definition F315 := Imp (Dia (Imp a (Box d))) (Imp (Box a) d).
Definition M315 : finmodel.
Proof.
refine (@FinModel bool (fun x y => x ==> y) (fun x y => x == y) (fun x n => (n == 0) || x) _ _ _ _ _).
- by case. - by do 3!case. - by move=> x y z /eqP<- r; exists y.
- by move=> x y z r /eqP<-; exists x. - by move=> x y n /eqP->.
Defined.
Example F315_not_provable : ~ prov true [:: Fm 0 out F315].
Proof.
have M4 : is4_model M315 by split; [case|do 3!case].
move/(sound_finite M4)/(_ false false erefl) => H.
suff : @forces M315 false d by [].
apply: H => //; exists true; split=> // w /eqP<- _ w' u /eqP<-; by case: u.
Qed.

(** ** Provable formulas.  We use the completeness of labIS4^s. *)
(** The formula of Figure 3 *)
Example fig3_provable : let A := Neg (Imp c (Dia b)) in
  prov true [:: Fm 0 out (Neg (Box (And (Dia A) (Dia b))))].
Proof.
move=> A; apply: completeness => M [rf tr] w0 w _ H.
have [[v [wv nv]] _] := H w w (mle_refl _) (rf w); apply: (nv v (mle_refl _)) => v' L _.
by have [w' [L' r]] := m_bc wv L; have [_] := H _ _ L' r.
Qed.
(** Example 3.35 *)
Example ax334_provable : prov true [:: Fm 0 out (Imp (Imp (Dia a) (Box b)) (Box (Imp a b)))].
Proof.
apply: completeness => M [rf tr] w0 w _ H w1 u L r v L' av.
have [t [L2 r2]] := m_bc r L'; apply: (H t (mle_trans L L2) _ t v (mle_refl _) r2); by exists v.
Qed.

(** ** Example 9.2: provable for IS4, but not for IK4 *)
Definition F92 := Box (Neg (Box Bot)).
Example F92_is4 : prov true [:: Fm 0 out F92].
Proof. by apply: completeness => M [rf tr] w w1 u _ _ v _ H; apply: (H v v (mle_refl _) (rf v)). Qed.
Definition M92 : finmodel.
Proof.
refine (@FinModel bool (fun x y => ~~ x && y) (fun x y => x == y) (fun _ _ => true) _ _ _ _ _) => //.
- by move=> x y z /eqP-> /eqP->. - by move=> x y z /eqP<- r; exists y.
- by move=> x y z r /eqP<-; exists x.
Defined.
Example F92_not_ik4 : ~ prov false [:: Fm 0 out F92].
Proof.
have M4 : ik4_model M92 by do 3!case.
move/(sound_finite_ik4 M4)/(_ false false true erefl erefl true erefl); apply.
by move=> w u /eqP<-.
Qed.
