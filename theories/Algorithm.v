(** * The full algorithm (Algorithm 3.31), its termination and correctness
    (Sections 3.8, 5, 6, 7) *)
From Stdlib Require List.
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Semantics Calculus Layers Loops Premises Kruskal Finite
  Unfold Sound Countermodel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.


Section Algorithm.
Variable F : form.
Notation lay := (lay F).

(** The sequent G is a tree of layers. *)
Inductive gt : Type := GN (L : lay) (ks : list gt).
Definition rt (t : gt) : lay := let: GN L _ := t in L.

Section GtInd.
Variable Q : gt -> Prop.
Hypothesis H : forall L ks, (forall k, List.In k ks -> Q k) -> Q (GN L ks).
Fixpoint gt_ind' (t : gt) : Q t :=
  let: GN L ks := t in
  H L ((fix go (l : list gt) : forall k, List.In k l -> Q k :=
    match l with
    | [::] => fun k h => match h with end
    | k0 :: l' => fun k h => match h with
        | or_introl E => match E in _ = z return Q z with erefl => gt_ind' k0 end
        | or_intror h' => go l' k h' end
    end) ks).
End GtInd.

(** [All p l]: all elements of [l] satisfy [p] *)
Fixpoint All (T : Type) (p : T -> Prop) (l : list T) : Prop :=
  if l is x :: l' then p x /\ All p l' else True.
Lemma AllP (T : Type) (p : T -> Prop) l : All p l <-> forall x, List.In x l -> p x.
Proof.
elim: l => /= [|a l IH]; first by split=> // _ x [].
split=> [[pa /IH h] x [<-//|/h//]|h]; split; first by apply: h; left.
by apply/IH => x xl; apply: h; right.
Qed.

(** The layer [L] is simulated by one of the layers below it. *)
Definition simd (anc : seq lay) (L : lay) := has (fun L' => simb L' L) anc.

(** The invariant of Lemma 3.32 for the part of G above the layers [anc]. *)
Fixpoint inv (P : seq lay) (anc : seq lay) (t : gt) : Prop :=
  let: GN L ks := t in
  [/\ good P L, folded P L, satisfied L & simd anc L -> ks = [::] ] /\
  All (inv P (L :: anc)) ks.

(** Step (3): every unhappy formula is in a layer that is simulated. *)
Fixpoint fin (anc : seq lay) (t : gt) : Prop :=
  let: GN L ks := t in
  simd anc L \/
  ((forall (x : L) C, demand x C -> pol C = out -> exists2 k, List.In k ks & serves x C (rt k)) /\
   All (fin (L :: anc)) ks).

(** A dead end that was found during the search *)
Definition deadend (P : seq lay) : Type :=
  {L : lay & {x : L & {C | good P L /\ dead P x C}}}.

(** ** Steps (2) - (4), for a fixed P *)
Section FixedP.
Variable P : seq lay.
Hypothesis Pn : forall K, List.In K P -> nice K /\ proper K.

(** A chain of layers: open, folded, pairwise different up to renaming *)
Definition chain (anc : seq lay) := All (fun L => good P L /\ folded P L) anc /\ uniq (map (@ccd F P) anc).

Lemma iso_simb (K L : lay) : nice L -> iso K L -> simb K L.
Proof.
move=> nL [f [g [fg gf /homP[f1 f2] /homP[g1 g2]]]]; apply/simbP; exists [set p | f p.1 == p.2].
have [r _] := nr nL; split.
- by apply/set0Pn; exists (g r, r); rewrite inE /= gf.
- move=> x' x; rewrite inE /= => /eqP <-; apply/eqP; rewrite eqEsubset f1 /=.
  by have := g1 (f x'); rewrite fg.
- by move=> x' x y; rewrite inE /= => /eqP <- /g2; rewrite fg => r'; exists (g y); rewrite ?inE //= gf.
- by move=> x' x y; rewrite inE /= => /eqP <- /g2; rewrite fg => r'; exists (g y); rewrite ?inE //= gf.
Qed.

Lemma chain_cons anc L : chain anc -> good P L -> folded P L -> ~~ simd anc L -> chain (L :: anc).
Proof.
move=> [A U] gL fL ns; split=> //=; rewrite U andbT; apply: contra ns.
elim: anc A {U} => //= K anc IH [[gK fK] A]; rewrite inE => /orP[/eqP E|/(IH A)->]; last by rewrite orbT.
have [nL _ _] := gL; have I : iso K L by apply: (ccd_iso gK fK gL fL); rewrite E.
  by rewrite (iso_simb nL I).
Qed.

Lemma chain_size anc : chain anc -> size anc <= #|Codes P|.
Proof. by move=> [_ /card_uniqP E]; rewrite -(size_map (@ccd F P)) -E; apply: max_card. Qed.

Definition result (anc : seq lay) (t : gt) : Type :=
  {t' | [/\ inv P anc t', fin anc t' & rt t' = rt t]} +
  {t' : gt & deadend P & inv P anc t' /\ rt t' = rt t}.

Definition kresult (anc : seq lay) (ks : list gt) : Type :=
  {ks' | [/\ All (inv P anc) ks', All (fin anc) ks' & map rt ks' = map rt ks]} +
  {ks' : list gt & deadend P & All (inv P anc) ks'}.

(** The layers that are already there are completed first ... *)
Lemma extend_kids anc : (forall t, inv P anc t -> result anc t) ->
  forall ks, All (inv P anc) ks -> kresult anc ks.
Proof.
move=> ext; elim=> [_|k ks IH /= [ik iks]]; first by left; exists [::].
have [[k' [i1 f1 r1]]|[k' D [i1 _]]] := ext k ik; last by right; exists (k' :: ks).
have [[ks' [i2 f2 r2]]|[ks' D i2]] := IH iks; last by right; exists (k' :: ks').
by left; exists (k' :: ks'); split=> //=; rewrite r1 r2.
Qed.

(** ... and then the unhappy formulas of [L] are lifted (Step (4)). *)
Lemma lift_demands anc (L : lay) : good P L -> folded P L ->
  (forall t, inv P (L :: anc) t -> result (L :: anc) t) ->
  forall (ds : seq (L * sform F)) ks, All (inv P (L :: anc)) ks -> All (fin (L :: anc)) ks ->
  {ks' | [/\ All (inv P (L :: anc)) ks', All (fin (L :: anc)) ks',
     forall k, List.In k ks -> List.In k ks' &
     forall x s, (x, s) \in ds -> demand x (val s) -> pol (val s) = out ->
        exists2 k, List.In k ks' & serves x (val s) (rt k)]} +
  {ks' : list gt & deadend P & All (inv P (L :: anc)) ks'}.
Proof.
move=> gL fL ext; elim=> [|[x s] ds IH] ks iks fks; first by left; exists ks.
have again ks1 : All (inv P (L :: anc)) ks1 -> All (fin (L :: anc)) ks1 ->
    (forall k, List.In k ks -> List.In k ks1) ->
    (demand x (val s) -> pol (val s) = out -> exists2 k, List.In k ks1 & serves x (val s) (rt k)) ->
  {ks' | [/\ All (inv P (L :: anc)) ks', All (fin (L :: anc)) ks',
     forall k, List.In k ks -> List.In k ks' &
     forall x0 s0, (x0, s0) \in (x, s) :: ds -> demand x0 (val s0) -> pol (val s0) = out ->
        exists2 k, List.In k ks' & serves x0 (val s0) (rt k)]} +
  {ks' : list gt & deadend P & All (inv P (L :: anc)) ks'}.
  move=> i1 f1 S1 D1; have [[ks' [i2 f2 S2 D2]]|D] := IH ks1 i1 f1; last by right.
  left; exists ks'; split=> // [k /S1/S2//|x0 s0]; rewrite inE => /orP[/eqP[-> ->]|]; last exact: D2.
  by move=> d o; have [k /S2 k1 k2] := D1 d o; exists k.
have [/andP[dx /eqP po]|nd] := boolP (demand x (val s) && (pol (val s) == out)); last first.
  by apply: (again ks) => // d o; case/negP: nd; rewrite d o eqxx.
have [hs|ns] := boolP (has (fun k => servesb x (val s) (rt k)) ks).
  by apply: (again ks) => // _ _; case/hasIn: hs => k kin /servesP; exists k.
have [[M MI oM]|bl] := prem_dec P x (val s); last by right; exists ks => //; exists L, x, (val s).
have [nL _ _] := gL; have [nM sM] := prem_nice nL MI.
have [L1 [g1 f1 h1]] := fold_ex Pn (And3 nM sM oM).
have [[L2 [g2 f2 h2 s2]]|[L2 [y [C [g2 _ _ D]]]]] := saturate Pn g1 f1; last first.
  by right; exists ks => //; exists L2, y, C.
have i2 : inv P (L :: anc) (GN L2 [::]) by split.
have sv : serves x (val s) L2.
  exact: serves_hle (serves_top nL dx po) (hle_trans (prem_hle MI) (hle_trans h1 h2)).
have [[k [ik fk rk]]|[k D [ik rk]]] := ext _ i2; last by right; exists (k :: ks).
apply: (again (k :: ks)) => //= [k' ?|_ _]; first by right.
by exists k; [left|rewrite rk].
Qed.

(** Lemma 5.3: for a fixed P, the search stops.  The parameter [n] bounds the
  number of further layers on a branch. *)
Lemma extend_rec n anc t : chain anc -> #|Codes P| < size anc + n -> inv P anc t -> result anc t.
Proof.
elim: n anc t => [|n IH] anc [L ks] ch lt [[gL fL sL nk] iks].
  by exfalso; move: lt; rewrite addn0 ltnNge chain_size.
have [si|ns] := boolP (simd anc L).
  by left; exists (GN L ks); have I0 : inv P anc (GN L ks) by []; split=> //; left.
have ch' := chain_cons ch gL fL ns.
have ext t : inv P (L :: anc) t -> result (L :: anc) t by apply: IH => //; rewrite /= addSnnS.
have mk ks' : All (inv P (L :: anc)) ks' -> inv P anc (GN L ks').
  by move=> h; split=> //; split=> // h'; rewrite h' in ns.
have [[ks1 [i1 f1 _]]|[ks1 D i1]] := extend_kids ext iks; last by right; exists (GN L ks1) => //; split=> //; exact: mk.
have [[ks2 [i2 f2 _ D2]]|[ks2 D i2]] := lift_demands gL fL ext (enum {: L * sform F}) i1 f1; last first.
  by right; exists (GN L ks2) => //; split=> //; exact: mk.
left; exists (GN L ks2); split=> //; first exact: mk.
right; split=> // x C d; have [s E] := sformP (hasf_sub (proj2 (andP d))); subst C.
by apply: D2; rewrite ?mem_enum.
Qed.

Theorem extend t : inv P [::] t -> result [::] t.
Proof. by apply: (@extend_rec #|Codes P|.+1); rewrite // add0n. Qed.
End FixedP.

(** ** Step (5): removing blocked layers *)
Fixpoint prune (P : seq lay) (t : gt) : option gt :=
  let: GN L ks := t in
  if blocked P L then None
  else Some (GN L (pmap (prune P) ks)).

(** Lemma 3.32(b): what is kept is still open and folded for the bigger P. *)
Lemma prune_inv P K anc t t' : inv P anc t -> prune (K :: P) t = Some t' ->
  inv (K :: P) anc t' /\ rt t' = rt t.
Proof.
elim/gt_ind': t anc t' => L ks IH anc t' [[[nL sL _] fL saL nk] iks] /=.
case: ifP => // /negbT oL [<-]; split=> //=; split.
  by split=> //; [exact: folded_cons|move=> /nk ->].
elim: ks IH iks {nk} => //= k ks IHks IH [ik iks].
have {}IHks := IHks (fun k' h => IH k' (or_intror h)) iks.
case E : (prune (K :: P) k) => [k'|] //=; split=> //.
by have [] := IH k (or_introl erefl) _ _ ik E.
Qed.

(** ** Completeness: the final sequent gives a countermodel (Theorem 6.3) *)
Fixpoint layers (t : gt) : seq lay :=
  let: GN L ks := t in L :: List.flat_map layers ks.

Lemma layers_rt t : List.In (rt t) (layers t).
Proof. by case: t => L ks; left. Qed.

Definition outok (Ls : seq lay) (L : lay) := forall (x : L) C, demand x C -> pol C = out ->
  exists2 L', List.In L' Ls & serves x C L'.

Lemma layers_ok P Ls t : forall anc, inv P anc t -> fin anc t ->
  (forall L, List.In L (layers t) -> List.In L Ls) ->
  (forall L, List.In L anc -> outok Ls L) ->
  forall L, List.In L (layers t) -> [/\ good P L, satisfied L & outok Ls L].
Proof.
elim/gt_ind': t => L ks IH anc [[gL fL sL nk] iks] fL' sub Hanc.
have oL : outok Ls L.
  case: fL' => [/hasIn[L' /Hanc o' S] x C d po|[D _] x C d po]; last first.
    have [k kin kS] := D x C d po; exists (rt k) => //; apply: sub; right.
    by apply/List.in_flat_map; exists k; split=> //; apply: layers_rt.
  have [nL _ _] := gL; have [E lE tE] := sim_lifting nL S; have [x' xx' Ex] := tE x.
  have d' : demand x' C by move: d; rewrite /demand /lab Ex.
  have [L2 L2in [E2 lE2 S2]] := o' x' C d' po; exists L2 => //.
  exists (fun a c => [exists b, E a b && E2 b c]); first exact: lifting_comp.
  case: C S2 {d d' po} => //= [A B [p [e2 ? ?]]|A [p [q [e2 ? ?]]]].
    by exists p; split=> //; apply/existsP; exists x'; apply/andP.
  by exists p, q; split=> //; apply/existsP; exists x'; apply/andP.
move=> K /= [<-//|/List.in_flat_map[k [kin Kk]]].
have [si|ns] := boolP (simd anc L); first by rewrite (nk si) in kin.
case: fL' => [si|[_ fks]]; first by rewrite si in ns.
apply: (IH k kin (L :: anc)) => //.
- exact: (proj1 (AllP _ _) iks).
- exact: (proj1 (AllP _ _) fks).
- by move=> K' K'in; apply: sub; right; apply/List.in_flat_map; exists k.
- by move=> K' /= [<-//|/Hanc].
Qed.

(** ** The main loop *)
Definition decision : Type :=
  {M : finmodel & {w : M | is4_model M /\ ~ @forces M w F}} + (prov true [:: Fm 0 out F]).

Definition hasF (L : lay) := exists x : L, lab x out F.
Lemma hasF_hle (K L : lay) : hasF K -> hle K L -> hasF L.
Proof. by move=> [x xF] /hleP[h Hh]; exists (h x); apply: lab_hom xF. Qed.

Lemma final P t : inv P [::] t -> fin [::] t -> hasF (rt t) -> decision.
Proof.
move=> it ft hF; left; have H := layers_ok it ft (fun L h => h) (fun L h => match h with end).
have ok : okLs (layers t).
  split.
  - by move=> L /H[[]].
  - by move=> L /H[[]].
  - by move=> L /H[[_ _ /norP[]]].
  - by move=> L /H[_ s _] x A /s/existsP[y /andP[? ?]]; exists y.
  - by move=> L /H[].
exists (cmodel (layers t)).
have E : exists w : cmodel (layers t), ~~ @fforces (cmodel (layers t)) w F.
  case: hF => x xF; have [w Hw] := countermodel ok (layers_rt t) xF.
  by exists w; apply/negP=> /fforcesP.
have [w Hw] := sigW E; exists w; split; first exact: cmodel_is4.
by move/fforcesP; apply/negP.
Qed.

(** Step (1): the initial layer *)
Definition L0 : lay := @Lay F unit (fun _ _ => true) (fun _ => addf set0 out F).
Lemma L0_nice : nice L0. Proof. by split=> //; exists tt. Qed.
Lemma L0_F : hasF L0.
Proof. by exists tt; rewrite /lab /= hasf_add ?eqxx // sub_refl. Qed.

(** Learned layers are proper and provable (Theorem 7.5) *)
Lemma learn_prov (P : seq lay) (L : lay) (x : L) (C : form) (nL : nice L)
    (Pn : forall K, List.In K P -> nice K /\ proper K) :
  (forall K, List.In K P -> prov true (seq_of K)) -> forall D : dead P x C,
  [/\ nice (learn nL Pn D), proper (learn nL Pn D), hle (learn nL Pn D) L &
    prov true (seq_of (learn nL Pn D))].
Proof.
move=> Pp D; have [nK pK KL [y Dy]] := learn_dead nL Pn D; split=> //; exact: dead_prov Pp nK pK Dy.
Qed.

Theorem run : forall X : lay -> Prop, wq (fun K L => hle K L) X -> forall P : seq lay,
  (forall K, List.In K P -> nice K /\ proper K) ->
  (forall K, List.In K P -> prov true (seq_of K)) ->
  (forall K, ptree K -> (forall K', List.In K' P -> ~~ hle K' K) -> X K) ->
  forall G : option gt, (forall t, G = Some t -> inv P [::] t /\ hasF (rt t)) -> decision.
Proof.
apply: wq_recT => X SELF P Pn Pp PX.
(* Step (5) *)
have learnt t : inv P [::] t -> hasF (rt t) -> deadend P -> decision.
  move=> it hF [L [x [C [gL D]]]]; have [nL _ oL] := gL.
  pose K := learn nL Pn D; have [nK pK KL prK] := learn_prov nL Pn Pp D.
  have XK : X K.
    apply: PX => // K' K'in; apply: contra oL => h; apply/orP; right.
    by apply/hasIn; exists K' => //; apply: hle_trans h KL.
  apply: (SELF K XK (K :: P) _ _ _ (prune (K :: P) t)).
  - by move=> K' [<-|/Pn].
  - by move=> K' [<-|/Pp].
  - move=> K' tK' H; split; first by apply: PX => // K2 h; apply: H; right.
    by apply/negP; apply: H; left.
  - by move=> t' E; have [? Er] := prune_inv it E; rewrite Er.
have search t : inv P [::] t -> hasF (rt t) -> decision.
  move=> it hF; have [[t' [i' f' r']]|[t' D [i' r']]] := extend Pn it.
    by apply: (final i' f'); rewrite r'.
  by apply: (learnt t') => //; rewrite r'.
case=> [t|_]; first by move=> /(_ t erefl)[]; exact: search.
(* Step (1) *)
have dec : {l | List.In l (semisat (@R F L0) (@lb F L0)) & ~~ blocked P (Lay (@R F L0) l)} +
    {forall l, List.In l (semisat (@R F L0) (@lb F L0)) -> blocked P (Lay (@R F L0) l)}.
  elim: (semisat _ _) => [|l s [[l' h1 h2]|IH]]; first by right.
    by left; exists l' => //; right.
  have [bl|ol] := boolP (blocked P (Lay (@R F L0) l)); last by left; exists l => //; left.
  by right=> l' [<-//|/IH].
case: dec => [[l li ol]|bl]; last first.
  right; apply: (@p_lrf _ _ 0); apply: (@p_Rrf _ _ 0) => //.
  apply: (@semisat_prov F L0 (fun _ => 0) (@lb F L0)) => [m mi G'|].
    apply: blocked_prov Pp _; exact: bl.
  split=> [z b A|_ _ _|_]; rewrite ?inE ?eqxx ?orbT //.
  by rewrite /lab /= hasf_add ?sub_refl // hasf0 orbF => /eqP[-> ->]; rewrite eqxx ?orbT.
have [Sl sl] := semisatP li.
have gM : good P (Lay (@R F L0) l) by split=> //; apply: (nice_relab l L0_nice).
have [L1 [g1 f1 h1]] := fold_ex Pn gM.
have h0 : hle L0 (Lay (@R F L0) l) by apply/hleP; exists id; apply/homP.
have F1 := hasF_hle (hasF_hle L0_F h0) h1.
have [[L2 [g2 f2 h2 s2]]|[L2 [y [C [g2 f2 h2 D]]]]] := saturate Pn g1 f1.
  by apply: (search (GN L2 [::])); [split|exact: hasF_hle F1 h2].
have [nL _ oL] := g2.
(* nothing is left of G *)
pose K := learn nL Pn D; have [nK pK KL prK] := learn_prov nL Pn Pp D.
have XK : X K.
  apply: PX => // K' K'in; apply: contra oL => h; apply/orP; right.
  by apply/hasIn; exists K' => //; apply: hle_trans h KL.
apply: (SELF K XK (K :: P) _ _ _ None) => //.
- by move=> K' [<-|/Pn].
- by move=> K' [<-|/Pp].
- move=> K' tK' H; split; first by apply: PX => // K2 h; apply: H; right.
  by apply/negP; apply: H; left.
Defined.

(** Theorem 5.5 (termination), 6.3 (completeness) and 7.5 (soundness): the
  algorithm always stops, either with a finite countermodel of [F], or with a
  proof of [F] in labIS4^s. *)
Theorem decide : decision.
Proof. by apply: (run (@kruskal F) (P := [::]) _ _ _ (G := None)). Defined.
End Algorithm.
