(** * Layers and clusters of sequents (Section 2.5) *)
From mathcomp Require Import all_ssreflect.
From IS4 Require Import Syntax Countermodel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section SeqLayers.
Variable G : sequent.
Notation "x 'R' y" := (RAt x y \in G) (at level 70).
Notation "x '≤' y" := (LAt x y \in G) (at level 70).
Implicit Types x y z u : nat.

(** Definition 2.27: the reflexive, symmetric and transitive closure of [R].
  A layer is an equivalence class; "the layer of x" is [conn x]. *)
Inductive conn x : nat -> Prop :=
| conn_refl : conn x x
| conn_fw y z : conn x y -> y R z -> conn x z
| conn_bw y z : conn x y -> z R y -> conn x z.

Lemma conn_trans x y z : conn x y -> conn y z -> conn x z.
Proof.
move=> xy yz; elim: yz => [//|u v _ h|u v _ h]; [exact: conn_fw h|exact: conn_bw h].
Qed.
Lemma conn_sym x y : conn x y -> conn y x.
Proof.
elim=> [|{}y z _ h yz|{}y z _ h zy]; first exact: conn_refl.
  by apply: conn_trans h; apply: conn_bw (conn_refl _) yz.
by apply: conn_trans h; apply: conn_fw (conn_refl _) zy.
Qed.

(** Proposition 2.29: two layers with a common label are equal. *)
Proposition layer_unique x1 x2 x : conn x1 x -> conn x2 x -> forall y, conn x1 y <-> conn x2 y.
Proof.
move=> h1 h2 y; split; apply: conn_trans; [apply: conn_trans h2 _|apply: conn_trans h1 _]; exact: conn_sym.
Qed.

(** Definition 2.28 *)
Definition layered1 := forall x y, conn x y -> x <> y -> ~ x ≤ y /\ ~ y ≤ x.
Definition layered2 := forall x x' y y', conn x y -> conn x' y' -> x ≤ x' -> x <> x' -> ~ y' ≤ y.
Definition layered := layered1 /\ layered2.

(** The relation [<=] on layers *)
Definition lle x y := exists x' y', [/\ conn x x', conn y y' & x' ≤ y'].

Hypothesis SH : struct_happy G.

(** Proposition 2.31 *)
Proposition fbc x y z : conn x y -> x ≤ z -> exists u, y ≤ u /\ conn z u.
Proof.
move=> c L; elim: c => [|{}y y' _ [u [yu zu]] r|{}y y' _ [u [yu zu]] r].
- by exists z; split=> //; apply: conn_refl.
- by have [v [y'v uv]] := sh_fc SH r yu; exists v; split=> //; apply: conn_fw uv.
- by have [v [y'v uv]] := sh_bc SH r yu; exists v; split=> //; apply: conn_bw uv.
Qed.

(** Proposition 2.32 *)
Proposition lle_refl x : x \in labels G -> lle x x.
Proof. by move=> h; exists x, x; split; [apply: conn_refl|apply: conn_refl|apply: (sh_lrf SH)]. Qed.
Proposition lle_trans x y z : lle x y -> lle y z -> lle x z.
Proof.
move=> [a [b [xa yb ab]]] [c [d [yc zd cd]]].
have [u [bu du]] := fbc (conn_trans (conn_sym yc) yb) cd.
by exists a, u; split=> //; [apply: conn_trans zd du|apply: (sh_ltr SH) ab bu].
Qed.
Proposition lle_anti x y : layered -> lle x y -> lle y x -> conn x y.
Proof.
move=> [_ H] [a [b [xa yb ab]]] [c [d [yc xd cd]]].
have [E|/eqP ne] := eqVneq a b; first by subst b; apply: conn_trans xa (conn_sym yb).
by case: (H a b d c (conn_trans (conn_sym xa) xd) (conn_trans (conn_sym yb) yc) ab ne).
Qed.

(** Remark 2.33 *)
Remark layered_anti : (forall x y, x ≤ y -> y ≤ x -> x = y) -> layered1 -> layered2.
Proof.
move=> anti H x x' y y' xy xy' L ne L'.
have [u [xu yu]] := fbc (conn_sym xy') L'.
have xu' := sh_ltr SH L xu; have cu := conn_trans xy yu.
have [E|/eqP nu] := eqVneq x u; last by case: (H x u cu nu).
by subst u; apply: ne; apply: anti.
Qed.

(** Definition 2.34 and Proposition 2.35.  [(i)], [(ii)] and [(iii)] for the
  layer of [x] *)
Definition no_future z := forall x, z ≤ x -> x = z.
Definition topmost x := forall y, lle x y -> conn x y.
Proposition topmost_i_ii x : layered -> topmost x -> forall z, conn x z -> no_future z.
Proof.
move=> [H _] tx z xz w L; have [//|/eqP ne] := eqVneq w z.
have xw : conn x w by apply: tx; exists z, w; split=> //; apply: conn_refl.
by case: (H w z (conn_trans (conn_sym xw) xz) ne).
Qed.
Proposition topmost_ii_iii x : (forall z, conn x z -> no_future z) -> exists2 z, conn x z & no_future z.
Proof. by move=> H; exists x; [|apply: H]; apply: conn_refl. Qed.
Proposition topmost_iii_i x : (exists2 z, conn x z & no_future z) -> topmost x.
Proof.
move=> [z xz nf] y [a [b [xa yb ab]]].
have [u [/nf E bu]] := fbc (conn_trans (conn_sym xa) xz) ab; subst u.
by apply: conn_trans xz _; apply: conn_sym; apply: conn_trans yb bu.
Qed.

(** Definition 2.36: [scl x y] says that [x] and [y] are in the same cluster. *)
Definition scl x y := x R y /\ y R x.
Lemma scl_equiv : [/\ forall x, x \in labels G -> scl x x, forall x y, scl x y -> scl y x &
  forall x y z, scl x y -> scl y z -> scl x z].
Proof.
split=> [x h|x y []|x y z [a b] [c d]]; [by split; apply: (sh_Rrf SH)|by split|].
by split; apply: (sh_Rtr SH); eassumption.
Qed.
Definition cR x y := exists x' y', [/\ scl x x', scl y y' & x' R y'].
Definition cle x y := forall x', scl x x' -> exists2 y', scl y y' & x' ≤ y'.

(** Proposition 2.37 *)
Lemma cRE x y : cR x y -> x R y.
Proof.
move=> [a [b [[xa _] [_ by'] ab]]].
exact: (sh_Rtr SH) (sh_Rtr SH xa ab) by'.
Qed.
Proposition cR_order : [/\ forall x, x \in labels G -> cR x x,
  forall x y z, cR x y -> cR y z -> cR x z & forall x y, cR x y -> cR y x -> scl x y].
Proof.
have ref x y : x R y -> scl x x /\ scl y y.
  move=> r; have hx : x \in labels G by apply/labelsP; exists (RAt x y); rewrite // !inE eqxx.
  have hy : y \in labels G by apply/labelsP; exists (RAt x y); rewrite // !inE eqxx orbT.
  by split; split; apply: (sh_Rrf SH).
split=> [x h|x y z /cRE a /cRE b|x y /cRE a /cRE b]; last by split.
  by have r := sh_Rrf SH h; have [? ?] := ref _ _ r; exists x, x.
by have r := sh_Rtr SH a b; have [? ?] := ref _ _ r; exists x, z.
Qed.
Proposition cle_order : layered -> [/\ forall x, x \in labels G -> cle x x,
  forall x y z, cle x y -> cle y z -> cle x z &
  forall x y, x \in labels G -> cle x y -> cle y x -> scl x y].
Proof.
move=> [_ H]; split=> [x _ x' xx'|x y z xy yz x' /xy[y' /yz[z' zz' L'] L]|x y hx xy yx].
- exists x' => //; apply: (sh_lrf SH); case: xx' => r _.
  by apply/labelsP; exists (RAt x x'); rewrite // !inE eqxx orbT.
- by exists z' => //; apply: (sh_ltr SH) L L'.
have [xx _] : scl x x by split; apply: (sh_Rrf SH).
have [b yb L] := xy x (conj xx xx); have [a [xa _] L'] := yx b yb.
have [E|/eqP ne] := eqVneq x b; first by subst b; case: yb.
by case: (H x b a b (conn_fw (conn_refl x) xa) (conn_refl b) L ne).
Qed.
End SeqLayers.
