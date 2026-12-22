module

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# The `q`-Distance Matrix, Exponential Distance Matrix, and Tree Determinant Formulas

This module develops the `q`-bracket `SimpleGraph.qBracket`, the `q`-distance matrix
`SimpleGraph.qDistanceMatrix`, the exponential distance matrix `SimpleGraph.expDistanceMatrix`,
the bordered `q`-distance matrix `SimpleGraph.qBorderedDistanceMatrix`, and the Bapat–Lal–Pati
/ Yan–Yeh determinant formulas for finite trees over an arbitrary commutative ring `R`, all
proved under standard Lean axioms.

## Main declarations

- **`q`-bracket (`SimpleGraph`)**: `qBracket`, `qBracket_def`, `qBracket_zero`, `qBracket_succ`,
  `qBracket_add_one`, `qBracket_one`, `qBracket_eval_one`, `qBracket_eval_zero`,
  `qBracket_neg_one`, `sub_one_mul_qBracket`, `qBracket_eq_div_of_ne_one`, `map_qBracket`,
  `qBracket_add`.
- **Distance matrices (`SimpleGraph`)**: `qDistanceMatrix`, `expDistanceMatrix`,
  `qBorderedDistanceMatrix`, `_def`/`_apply` APIs, `_self`, `isSymm_*`, `Iso.reindex_*`, `map_*`,
  `*_one`, and `sub_one_smul_qDistanceMatrix`.
- **Tree determinant formulas (`SimpleGraph.IsTree`)**: `det_expDistanceMatrix`,
  `det_qBorderedDistanceMatrix_of_subsingleton`, `det_qBorderedDistanceMatrix`,
  `det_qDistanceMatrix_of_subsingleton`, `det_qDistanceMatrix`, `det_qDistanceMatrix_zpow`,
  `det_distanceMatrix_of_subsingleton`, `det_distanceMatrix`.
- **Concrete witnesses and sharpness (`SimpleGraph`)**: `det_*_pathGraph_{two,three,four}`,
  `det_*_top_fin_three`, and `det_*_top_fin_three_ne`.

## References

* Rakesh Jana, *Inverse Formulae for $q$-analogues of Bipartite Distance Matrix*,
  arXiv:2309.10320 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. The `q`-Bracket -/

section QBracket

/-- The `q`-bracket `[k]_q = ∑ i ∈ Finset.range k, q ^ i` over a semiring `R`. -/
def qBracket {R : Type*} [Semiring R] (q : R) (k : ℕ) : R :=
  ∑ i ∈ Finset.range k, q ^ i

theorem qBracket_def {R : Type*} [Semiring R] (q : R) (k : ℕ) :
    qBracket q k = ∑ i ∈ Finset.range k, q ^ i := by rfl

@[simp, grind =]
theorem qBracket_zero {R : Type*} [Semiring R] (q : R) : qBracket q 0 = 0 := by
  rw [qBracket_def, Finset.range_zero, Finset.sum_empty]

@[grind =]
theorem qBracket_succ {R : Type*} [Semiring R] (q : R) (k : ℕ) :
    qBracket q (k + 1) = 1 + q * qBracket q k := by
  rw [qBracket_def, Finset.sum_range_succ', pow_zero, add_comm, qBracket_def, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ pow_succ' q i

theorem qBracket_add_one {R : Type*} [Semiring R] (q : R) (k : ℕ) :
    qBracket q (k + 1) = qBracket q k + q ^ k := by
  rw [qBracket_def, Finset.sum_range_succ, qBracket_def]

@[simp, grind =]
theorem qBracket_one {R : Type*} [Semiring R] (q : R) : qBracket q 1 = 1 := by
  rw [qBracket_def, Finset.range_one, Finset.sum_singleton, pow_zero]

@[simp]
theorem qBracket_eval_one {R : Type*} [Semiring R] (k : ℕ) :
    qBracket (1 : R) k = (k : R) := by
  simp [qBracket_def]

theorem qBracket_eval_zero {R : Type*} [Semiring R] (k : ℕ) :
    qBracket (0 : R) k = if k = 0 then 0 else 1 := by
  cases k with
  | zero => simp
  | succ k => simp [qBracket_succ]

theorem qBracket_neg_one {R : Type*} [Ring R] (k : ℕ) :
    qBracket (-1 : R) k = if Even k then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qBracket_succ, ih]
    by_cases hk : Even k
    · have hk' : ¬Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hk']
    · have hk' : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simp [hk, hk']

theorem sub_one_mul_qBracket {R : Type*} [Ring R] (q : R) (k : ℕ) :
    (q - 1) * qBracket q k = q ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qBracket_add_one, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

theorem qBracket_eq_div_of_ne_one {K : Type*} [Field K] {q : K} (hq : q ≠ 1) (k : ℕ) :
    qBracket q k = (q ^ k - 1) / (q - 1) :=
  eq_div_of_mul_eq (sub_ne_zero.mpr hq) (by rw [mul_comm, sub_one_mul_qBracket])

theorem map_qBracket {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (q : R) (k : ℕ) :
    f (qBracket q k) = qBracket (f q) k := by
  simp [qBracket_def]

theorem qBracket_add {R : Type*} [Semiring R] (q : R) (a b : ℕ) :
    qBracket q (a + b) = qBracket q a + q ^ a * qBracket q b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, qBracket_succ, ih, qBracket_succ, mul_add, ← add_assoc, ← mul_assoc,
      ← pow_succ']

end QBracket

/-! ### 2. `q`-Distance, Exponential Distance, and Bordered Matrices -/

section QDistanceMatrices

variable {V W R : Type*}

/-- The *`q`-distance matrix* `D_q(G)` of a simple graph `G` with entries in a semiring `R`,
whose `(u, v)`-entry is `[G.dist u v]_q`. -/
noncomputable def qDistanceMatrix [Semiring R] (G : SimpleGraph V) (q : R) : Matrix V V R :=
  Matrix.of fun u v ↦ qBracket q (G.dist u v)

theorem qDistanceMatrix_def [Semiring R] (G : SimpleGraph V) (q : R) :
    G.qDistanceMatrix q = Matrix.of fun u v ↦ qBracket q (G.dist u v) := by rfl

@[simp, grind =]
theorem qDistanceMatrix_apply [Semiring R] (G : SimpleGraph V) (q : R) (u v : V) :
    G.qDistanceMatrix q u v = qBracket q (G.dist u v) := by rfl

/-- Every diagonal entry of `G.qDistanceMatrix q` is `0`. -/
theorem qDistanceMatrix_self [Semiring R] (G : SimpleGraph V) (q : R) (v : V) :
    G.qDistanceMatrix q v v = 0 := by
  simp

/-- The `q`-distance matrix `G.qDistanceMatrix q` is symmetric. -/
theorem isSymm_qDistanceMatrix [Semiring R] (G : SimpleGraph V) (q : R) :
    (G.qDistanceMatrix q).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, qDistanceMatrix_apply, G.dist_comm]

/-- A graph isomorphism `e : G ≃g H` conjugates `G.qDistanceMatrix q` to
`H.qDistanceMatrix q`. -/
theorem Iso.reindex_qDistanceMatrix [Semiring R] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (q : R) : (G.qDistanceMatrix q).reindex e e = H.qDistanceMatrix q := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change G.qDistanceMatrix q (e.symm u) (e.symm v) = H.qDistanceMatrix q u v
  simp only [qDistanceMatrix_apply]
  have h := e.dist_eq (e.symm u) (e.symm v)
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  rw [h]

/-- Ring homomorphisms commute with `SimpleGraph.qDistanceMatrix`. -/
theorem map_qDistanceMatrix {S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (G : SimpleGraph V) (q : R) :
    (G.qDistanceMatrix q).map f = G.qDistanceMatrix (f q) := by
  ext u v
  simp [map_qBracket]

/-- At `q = 1`, `G.qDistanceMatrix 1` coincides with `G.distanceMatrix R`. -/
theorem qDistanceMatrix_one [Semiring R] (G : SimpleGraph V) :
    G.qDistanceMatrix (1 : R) = G.distanceMatrix R := by
  ext u v; simp

/-- The *exponential distance matrix* `E_q(G)` of a simple graph `G` with entries in a semiring
`R`, whose `(u, v)`-entry is `q ^ G.dist u v`. -/
noncomputable def expDistanceMatrix [Semiring R] (G : SimpleGraph V) (q : R) : Matrix V V R :=
  Matrix.of fun u v ↦ q ^ G.dist u v

theorem expDistanceMatrix_def [Semiring R] (G : SimpleGraph V) (q : R) :
    G.expDistanceMatrix q = Matrix.of fun u v ↦ q ^ G.dist u v := by rfl

@[simp, grind =]
theorem expDistanceMatrix_apply [Semiring R] (G : SimpleGraph V) (q : R) (u v : V) :
    G.expDistanceMatrix q u v = q ^ G.dist u v := by rfl

/-- Every diagonal entry of `G.expDistanceMatrix q` is `1`. -/
theorem expDistanceMatrix_self [Semiring R] (G : SimpleGraph V) (q : R) (v : V) :
    G.expDistanceMatrix q v v = 1 := by
  simp

/-- The exponential distance matrix `G.expDistanceMatrix q` is symmetric. -/
theorem isSymm_expDistanceMatrix [Semiring R] (G : SimpleGraph V) (q : R) :
    (G.expDistanceMatrix q).IsSymm := by
  ext u v; simp only [Matrix.transpose_apply, expDistanceMatrix_apply, G.dist_comm]

/-- A graph isomorphism `e : G ≃g H` conjugates `G.expDistanceMatrix q` to
`H.expDistanceMatrix q`. -/
theorem Iso.reindex_expDistanceMatrix [Semiring R] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (q : R) : (G.expDistanceMatrix q).reindex e e = H.expDistanceMatrix q := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  change G.expDistanceMatrix q (e.symm u) (e.symm v) = H.expDistanceMatrix q u v
  simp only [expDistanceMatrix_apply]
  have h := e.dist_eq (e.symm u) (e.symm v)
  rw [e.apply_symm_apply, e.apply_symm_apply] at h
  rw [h]

/-- Ring homomorphisms commute with `SimpleGraph.expDistanceMatrix`. -/
theorem map_expDistanceMatrix {S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (G : SimpleGraph V) (q : R) :
    (G.expDistanceMatrix q).map f = G.expDistanceMatrix (f q) := by
  ext u v; simp

/-- At `q = 1`, `G.expDistanceMatrix 1` equals the all-ones matrix
`Matrix.of fun _ _ ↦ (1 : R)`. -/
theorem expDistanceMatrix_one [Semiring R] (G : SimpleGraph V) :
    G.expDistanceMatrix (1 : R) = Matrix.of (fun _ _ ↦ (1 : R)) := by
  ext u v; simp

/-- Scaling `G.qDistanceMatrix q` by `q - 1` yields `G.expDistanceMatrix q` minus the all-ones
matrix over any ring `R`. -/
theorem sub_one_smul_qDistanceMatrix [Ring R] (G : SimpleGraph V) (q : R) :
    (q - 1) • G.qDistanceMatrix q = G.expDistanceMatrix q - Matrix.of (fun _ _ ↦ (1 : R)) := by
  ext u v
  simp [sub_one_mul_qBracket]

/-- The *bordered `q`-distance matrix* `B_q(G; a)` indexed by `Option V`, obtained by bordering
`G.qDistanceMatrix q` with `a` at `(none, none)` and `1` along the remaining entries of row
`none` and column `none`. -/
noncomputable def qBorderedDistanceMatrix [Semiring R] (G : SimpleGraph V) (q a : R) :
    Matrix (Option V) (Option V) R :=
  Matrix.of fun i j ↦ match i, j with
    | none, none => a
    | none, some _ => 1
    | some _, none => 1
    | some u, some v => G.qDistanceMatrix q u v

theorem qBorderedDistanceMatrix_def [Semiring R] (G : SimpleGraph V) (q a : R) :
    G.qBorderedDistanceMatrix q a = Matrix.of fun i j ↦ match i, j with
      | none, none => a
      | none, some _ => 1
      | some _, none => 1
      | some u, some v => G.qDistanceMatrix q u v := by rfl

@[simp, grind =]
theorem qBorderedDistanceMatrix_apply_none_none [Semiring R] (G : SimpleGraph V) (q a : R) :
    G.qBorderedDistanceMatrix q a none none = a := by rfl

@[simp, grind =]
theorem qBorderedDistanceMatrix_apply_none_some [Semiring R] (G : SimpleGraph V) (q a : R)
    (v : V) : G.qBorderedDistanceMatrix q a none (some v) = 1 := by rfl

@[simp, grind =]
theorem qBorderedDistanceMatrix_apply_some_none [Semiring R] (G : SimpleGraph V) (q a : R)
    (u : V) : G.qBorderedDistanceMatrix q a (some u) none = 1 := by rfl

@[simp, grind =]
theorem qBorderedDistanceMatrix_apply_some_some [Semiring R] (G : SimpleGraph V) (q a : R)
    (u v : V) :
    G.qBorderedDistanceMatrix q a (some u) (some v) = G.qDistanceMatrix q u v := by rfl

/-- The bordered `q`-distance matrix `G.qBorderedDistanceMatrix q a` is symmetric. -/
theorem isSymm_qBorderedDistanceMatrix [Semiring R] (G : SimpleGraph V) (q a : R) :
    (G.qBorderedDistanceMatrix q a).IsSymm := by
  ext (u | u) (v | v) <;> simp [G.dist_comm]

end QDistanceMatrices

/-! ### 3. Tree Distance Determinant Formulas -/

section TreeDeterminants

private lemma IsTree.exists_pendant_adj {V : Type*} [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    ∃ x y : V, T.degree x = 1 ∧ T.Adj x y ∧ x ≠ y := by
  obtain ⟨x, hx_le⟩ := hT.isAcyclic.exists_degree_le_one
  have hx_pos : 0 < T.degree x :=
    lt_of_lt_of_le hT.preconnected.minDegree_pos_of_nontrivial (T.minDegree_le_degree x)
  have hx : T.degree x = 1 := Nat.le_antisymm hx_le hx_pos
  obtain ⟨y, hxy, -⟩ := (T.degree_eq_one_iff_existsUnique_adj).mp hx
  exact ⟨x, y, hx, hxy, hxy.ne⟩

private lemma IsTree.dist_induce_compl_singleton {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x : V} (hx_conn : (T.induce ({x}ᶜ : Set V)).Connected)
    (u v : ({x}ᶜ : Set V)) :
    (T.induce ({x}ᶜ : Set V)).dist u v = T.dist u.val v.val := by
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist u.val v.val
  obtain ⟨q, hq, hqlen⟩ := hx_conn.exists_path_of_dist u v
  let f : T.induce ({x}ᶜ : Set V) →g T := ⟨Subtype.val, fun h ↦ h⟩
  let qT : T.Walk u.val v.val := q.map f
  have hqT : qT.IsPath := hq.map Subtype.coe_injective
  have heq : (⟨p, hp⟩ : T.Path u.val v.val) = ⟨qT, hqT⟩ :=
    (hT.isAcyclic.subsingleton_path u.val v.val).elim _ _
  have hlen : p.length = qT.length := congrArg (fun r : T.Path u.val v.val ↦ r.val.length) heq
  simp only [qT, Walk.length_map] at hlen
  rw [← hplen, hlen, hqlen]

private lemma IsTree.dist_pendant_eq {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (hxy : T.Adj x y) (hx_conn : (T.induce ({x}ᶜ : Set V)).Connected)
    (u : ({x}ᶜ : Set V)) :
    T.dist x u.val = (T.induce ({x}ᶜ : Set V)).dist ⟨y, hxy.symm.ne⟩ u + 1 := by
  let y' : ({x}ᶜ : Set V) := ⟨y, hxy.symm.ne⟩
  obtain ⟨q, hq, hqlen⟩ := hx_conn.exists_path_of_dist y' u
  let f : T.induce ({x}ᶜ : Set V) →g T := ⟨Subtype.val, fun h ↦ h⟩
  let qT : T.Walk y u.val := q.map f
  have hqT : qT.IsPath := hq.map Subtype.coe_injective
  have hx_not_mem : x ∉ qT.support := by
    intro hmem
    simp only [qT, Walk.support_map, List.mem_map] at hmem
    obtain ⟨z, _, hz⟩ := hmem
    exact z.property hz
  let w : T.Walk x u.val := Walk.cons hxy qT
  have hw : w.IsPath := (Walk.cons_isPath_iff hxy qT).mpr ⟨hqT, hx_not_mem⟩
  obtain ⟨p, hp, hplen⟩ := hT.connected.exists_path_of_dist x u.val
  have heq : (⟨p, hp⟩ : T.Path x u.val) = ⟨w, hw⟩ :=
    (hT.isAcyclic.subsingleton_path x u.val).elim _ _
  have hlen : p.length = w.length := congrArg (fun r : T.Path x u.val ↦ r.val.length) heq
  simp only [w, qT, Walk.length_cons, Walk.length_map] at hlen
  change T.dist x u.val = (T.induce ({x}ᶜ : Set V)).dist y' u + 1
  rw [← hplen, hlen, hqlen]

private lemma card_compl_singleton_eq {V : Type*} [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card ({x}ᶜ : Set V) = Fintype.card V - 1 := by
  have h1 : Fintype.card {v : V // v = x} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨x, rfl⟩, fun y ↦ Subtype.ext y.property⟩
  change Fintype.card {v : V // ¬v = x} = Fintype.card V - 1
  rw [Fintype.card_subtype_compl, h1]

private lemma det_expDistanceMatrix_aux {R : Type*} [CommRing R] (q : R) :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V},
      Fintype.card V = n → T.IsTree →
      (T.expDistanceMatrix q).det = (1 - q ^ 2) ^ (n - 1) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ T hcard hT
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
    omega
  | succ m ih =>
    intro V _ _ T hcard hT
    cases m with
    | zero =>
      have : (1 : ℕ) - 1 = 0 := rfl
      rw [this, pow_zero]
      have v₀ : V := hT.connected.nonempty.some
      rw [Matrix.det_eq_elem_of_card_eq_one hcard v₀, expDistanceMatrix_apply, dist_self,
        pow_zero]
    | succ k =>
      classical
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, y, hx, hxy, hne⟩ := hT.exists_pendant_adj
      let V' := ({x}ᶜ : Set V)
      let T' : SimpleGraph V' := T.induce ({x}ᶜ : Set V)
      have hconn' : T'.Connected := hT.connected.induce_compl_singleton_of_degree_eq_one hx
      have hT' : T'.IsTree := ⟨hconn', hT.isAcyclic.induce _⟩
      have hcard' : Fintype.card V' = k + 1 := by
        have hc : Fintype.card V' = Fintype.card V - 1 := by
          convert card_compl_singleton_eq x
        rw [hc, hcard]
        omega
      let y' : V' := ⟨y, hne.symm⟩
      let M := T.expDistanceMatrix q
      let M₁ := M.updateRow x (M x + (-q) • M y)
      have hdet₁ : M₁.det = M.det := Matrix.det_updateRow_add_smul_self M hne (-q)
      let e : V' ⊕ Unit ≃ V :=
        { toFun := Sum.elim Subtype.val (fun _ ↦ x)
          invFun := fun v ↦ if hv : v = x then Sum.inr () else Sum.inl ⟨v, hv⟩
          left_inv := by
            rintro (u | ⟨⟩)
            · have hu : u.val ≠ x := u.property
              simp [hu]
            · simp
          right_inv := fun v ↦ by
            by_cases hv : v = x <;> simp [hv] }
      have hsub : M₁.submatrix e e =
          Matrix.fromBlocks (T'.expDistanceMatrix q) (Matrix.of fun u _ ↦ M₁ u.val x) 0
            (Matrix.of fun _ _ ↦ 1 - q ^ 2) := by
        ext (u | ⟨⟩) (v | ⟨⟩)
        · have hu : u.val ≠ x := u.property
          simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Sum.elim_inl]
          change M₁ u.val v.val = T'.expDistanceMatrix q u v
          simp only [M₁, Matrix.updateRow_ne hu, M, expDistanceMatrix_apply]
          rw [hT.dist_induce_compl_singleton hconn' u v]
        · simp [e]
        · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl]
          change M₁ x v.val = 0
          simp only [M₁, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M,
            expDistanceMatrix_apply]
          have hd1 : T.dist x v.val = T'.dist y' v + 1 := hT.dist_pendant_eq hxy hconn' v
          have hd2 : T.dist y v.val = T'.dist y' v :=
            (hT.dist_induce_compl_singleton hconn' y' v).symm
          rw [hd1, hd2, pow_succ']
          ring
        · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Sum.elim_inr]
          change M₁ x x = 1 - q ^ 2
          simp only [M₁, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M,
            expDistanceMatrix_apply]
          have hd : T.dist y x = 1 := dist_eq_one_iff_adj.mpr hxy.symm
          rw [dist_self, pow_zero, hd, pow_one]
          ring
      have hdet_blk : M₁.det = (T'.expDistanceMatrix q).det * (1 - q ^ 2) := by
        rw [← Matrix.det_submatrix_equiv_self e M₁, hsub, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_unique (Matrix.of fun (_ _ : Unit) ↦ 1 - q ^ 2)]
        rfl
      have hih := ih hcard' hT'
      rw [← hdet₁, hdet_blk, hih, show k + 1 - 1 = k from rfl,
        show k + 1 + 1 - 1 = k + 1 from rfl]
      exact (pow_succ (1 - q ^ 2) k).symm

/-- **Exponential distance matrix determinant of a finite tree**: over any commutative ring `R`,
`(T.expDistanceMatrix q).det = (1 - q ^ 2) ^ (Fintype.card V - 1)`. -/
theorem IsTree.det_expDistanceMatrix {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    {T : SimpleGraph V} (hT : T.IsTree) (q : R) :
    (T.expDistanceMatrix q).det = (1 - q ^ 2) ^ (Fintype.card V - 1) :=
  det_expDistanceMatrix_aux q (Fintype.card V) rfl hT

private lemma det_two_bordered_matrix {W R : Type*} [Fintype W] [DecidableEq W] [CommRing R]
    (N : Matrix (Unit ⊕ Option W) (Unit ⊕ Option W) R) (M : Matrix W W R) (d c : R)
    (h00 : N (Sum.inl ()) (Sum.inl ()) = d)
    (h01 : N (Sum.inl ()) (Sum.inr none) = c)
    (h0u : ∀ w : W, N (Sum.inl ()) (Sum.inr (some w)) = 0)
    (h10 : N (Sum.inr none) (Sum.inl ()) = c)
    (hu0 : ∀ w : W, N (Sum.inr (some w)) (Sum.inl ()) = 0)
    (huv : ∀ u v : W, N (Sum.inr (some u)) (Sum.inr (some v)) = M u v) :
    N.det = d * (N.submatrix Sum.inr Sum.inr).det - c ^ 2 * M.det := by
  let r₁ : Unit ⊕ Option W → R := fun
    | Sum.inl () => d
    | Sum.inr _ => 0
  let r₂ : Unit ⊕ Option W → R := fun
    | Sum.inl () => 0
    | Sum.inr none => c
    | Sum.inr (some _) => 0
  have hrow : N (Sum.inl ()) = r₁ + r₂ := by
    ext (⟨⟩ | (⟨⟩ | w)) <;> simp [r₁, r₂, h00, h01, h0u]
  have hsplit :
      N.det = (N.updateRow (Sum.inl ()) r₁).det + (N.updateRow (Sum.inl ()) r₂).det := by
    rw [← Matrix.det_updateRow_add N (Sum.inl ()) r₁ r₂, ← hrow, Matrix.updateRow_eq_self]
  let N₁ := N.updateRow (Sum.inl ()) r₁
  have hN₁ : N₁ = Matrix.fromBlocks (Matrix.of fun _ _ ↦ d) 0
      (Matrix.of fun i _ ↦ N (Sum.inr i) (Sum.inl ())) (N.submatrix Sum.inr Sum.inr) := by
    ext (⟨⟩ | i) (⟨⟩ | j)
    · simp [N₁, r₁]
    · rcases j with _ | w <;> simp [N₁, r₁]
    · simp [N₁]
    · simp [N₁]
  have hdet₁ : N₁.det = d * (N.submatrix Sum.inr Sum.inr).det := by
    rw [hN₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]; rfl
  let C := N.updateRow (Sum.inl ()) r₂
  let σ : Equiv.Perm (Unit ⊕ Option W) := Equiv.swap (Sum.inl ()) (Sum.inr none)
  have hne : (Sum.inl () : Unit ⊕ Option W) ≠ Sum.inr none := by simp
  have hperm : (C.submatrix σ id).det = -C.det := by
    rw [Matrix.det_permute, Equiv.Perm.sign_swap hne]; simp
  let C' := C.submatrix σ id
  let D' : Matrix (Option W) (Option W) R := Matrix.of fun i j ↦ C' (Sum.inr i) (Sum.inr j)
  have hC' : C' = Matrix.fromBlocks (Matrix.of fun _ _ ↦ c)
      (Matrix.of fun _ j ↦ C' (Sum.inl ()) (Sum.inr j)) 0 D' := by
    ext (⟨⟩ | i) (⟨⟩ | j)
    · simp [C', σ, C, h10]
    · rfl
    · rcases i with _ | u
      · simp [C', σ, C, r₂]
      · have hne1 : (Sum.inr (some u) : Unit ⊕ Option W) ≠ Sum.inl () := by simp
        have hne2 : (Sum.inr (some u) : Unit ⊕ Option W) ≠ Sum.inr none := by simp
        simp [C', σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2, C, hu0 u]
    · rfl
  let eOpt : Unit ⊕ W ≃ Option W :=
    { toFun := Sum.elim (fun _ ↦ none) some
      invFun := fun | none => Sum.inl () | some w => Sum.inr w
      left_inv := by rintro (⟨⟩ | w) <;> rfl
      right_inv := by rintro (_ | w) <;> rfl }
  have hD' : D'.submatrix eOpt eOpt = Matrix.fromBlocks (Matrix.of fun _ _ ↦ c) 0
      (Matrix.of fun u _ ↦ D' (some u) none) M := by
    ext (⟨⟩ | u) (⟨⟩ | v)
    · simp [D', C', σ, eOpt, C, r₂]
    · simp [D', C', σ, eOpt, C, r₂]
    · rfl
    · have hne1 : (Sum.inr (some u) : Unit ⊕ Option W) ≠ Sum.inl () := by simp
      have hne2 : (Sum.inr (some u) : Unit ⊕ Option W) ≠ Sum.inr none := by simp
      simp [D', C', σ, eOpt, Equiv.swap_apply_of_ne_of_ne hne1 hne2, C, huv u v]
  have hdetD' : D'.det = c * M.det := by
    rw [← Matrix.det_submatrix_equiv_self eOpt D', hD', Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_unique]; rfl
  have hdetC' : C'.det = c ^ 2 * M.det := by
    rw [hC', Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique, Matrix.of_apply, hdetD',
      ← mul_assoc, ← sq]
  have hdet₂ : C.det = -(c ^ 2 * M.det) := by rw [← hdetC', hperm, neg_neg]
  rw [hsplit]
  change N₁.det + C.det = d * (N.submatrix Sum.inr Sum.inr).det - c ^ 2 * M.det
  rw [hdet₁, hdet₂, sub_eq_add_neg]

private lemma det_qDistanceMatrix_aux {R : Type*} [CommRing R] (q : R) :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V},
      Fintype.card V = n → T.IsTree →
      (2 ≤ n → (T.qDistanceMatrix q).det =
        (-1) ^ (n - 1) * ((n : R) - 1) * (1 + q) ^ (n - 2)) ∧
      ∀ a : R, (T.qBorderedDistanceMatrix q a).det =
        if n = 1 then -1
        else (-1) ^ (n - 1) * (1 + q) ^ (n - 2) *
          (((n : R) - 1) * (a - 2) + ((n : R) - 2) * (1 + q)) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ T hcard hT
    have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
    omega
  | succ m ih =>
    intro V _ _ T hcard hT
    cases m with
    | zero =>
      refine ⟨fun h2 ↦ absurd h2 (by omega), fun a ↦ ?_⟩
      simp only [Nat.reduceAdd, ↓reduceIte]
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      let v₀ : V := hT.connected.nonempty.some
      let e : Fin 2 ≃ Option V :=
        { toFun := fun i ↦ if i = 0 then none else some v₀
          invFun := fun
            | none => (0 : Fin 2)
            | some _ => 1
          left_inv := fun i ↦ by fin_cases i <;> simp
          right_inv := fun
            | none => rfl
            | some v => by simp [Subsingleton.elim v v₀] }
      rw [← Matrix.det_submatrix_equiv_self e (T.qBorderedDistanceMatrix q a), Matrix.det_fin_two]
      simp [e]
    | succ k =>
      classical
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨x, y, hx, hxy, hne⟩ := hT.exists_pendant_adj
      let V' := ({x}ᶜ : Set V)
      let T' : SimpleGraph V' := T.induce ({x}ᶜ : Set V)
      have hconn' : T'.Connected := hT.connected.induce_compl_singleton_of_degree_eq_one hx
      have hT' : T'.IsTree := ⟨hconn', hT.isAcyclic.induce _⟩
      have hcard' : Fintype.card V' = k + 1 := by
        have hc : Fintype.card V' = Fintype.card V - 1 := by
          convert card_compl_singleton_eq x
        rw [hc, hcard]
        omega
      let y' : V' := ⟨y, hne.symm⟩
      have hih := ih hcard' hT'
      have hdist_sub : ∀ u v : V', T.dist u.val v.val = T'.dist u v :=
        fun u v ↦ (hT.dist_induce_compl_singleton hconn' u v).symm
      have hdist_xu : ∀ u : V', T.dist x u.val = T'.dist y' u + 1 :=
        fun u ↦ hT.dist_pendant_eq hxy hconn' u
      have hdist_ux : ∀ u : V', T.dist u.val x = T'.dist u y' + 1 := fun u ↦ by
        rw [T.dist_comm, hdist_xu u, T'.dist_comm]
      have hstep_row : ∀ u : V',
          qBracket q (T.dist x u.val) + (-q) * qBracket q (T.dist y u.val) = 1 := fun u ↦ by
        rw [hdist_xu u, hdist_sub y' u, qBracket_succ]; ring
      have hstep_col : ∀ u : V',
          qBracket q (T.dist u.val x) + (-q) * qBracket q (T.dist u.val y) = 1 := fun u ↦ by
        rw [hdist_ux u, hdist_sub u y', qBracket_succ]; ring
      have hdet_q : (T.qDistanceMatrix q).det = (T'.qBorderedDistanceMatrix q (-2 * q)).det := by
        let M := T.qDistanceMatrix q
        let M₁ := M.updateRow x (M x + (-q) • M y)
        let M₂ := M₁.updateCol x (fun i ↦ M₁ i x + (-q) • M₁ i y)
        have h1 : M₁.det = M.det := Matrix.det_updateRow_add_smul_self M hne (-q)
        have h2 : M₂.det = M₁.det := Matrix.det_updateCol_add_smul_self M₁ hne (-q)
        let e : Option V' ≃ V :=
          { toFun := fun | none => x | some u => u.val
            invFun := fun v ↦ if hv : v = x then none else some ⟨v, hv⟩
            left_inv := by
              rintro (_ | u)
              · simp
              · have hu : u.val ≠ x := u.property; simp [hu]
            right_inv := fun v ↦ by by_cases hv : v = x <;> simp [hv] }
        have hsub : M₂.submatrix e e = T'.qBorderedDistanceMatrix q (-2 * q) := by
          ext (⟨⟩ | u) (⟨⟩ | v)
          · have h1 : T.dist x y = 1 := dist_eq_one_iff_adj.mpr hxy
            have h2 : T.dist y x = 1 := dist_eq_one_iff_adj.mpr hxy.symm
            simp [M₂, M₁, e, M, h1, h2]; ring
          · have hv : v.val ≠ x := v.property
            simpa [M₂, Matrix.updateCol_ne hv, M₁, Matrix.updateRow_self, e, M] using hstep_row v
          · have hu : u.val ≠ x := u.property
            simpa [M₂, Matrix.updateCol_self, M₁, Matrix.updateRow_ne hu, e, M] using hstep_col u
          · have hu : u.val ≠ x := u.property
            have hv : v.val ≠ x := v.property
            simp [M₂, Matrix.updateCol_ne hv, M₁, Matrix.updateRow_ne hu, e, M, hdist_sub u v]
        rw [← h1, ← h2, ← Matrix.det_submatrix_equiv_self e M₂, hsub]
      refine ⟨fun _ ↦ ?_, fun a ↦ ?_⟩
      · rw [hdet_q, hih.2 (-2 * q)]
        cases k with
        | zero => simp; ring
        | succ k' =>
          have hne1 : k' + 1 + 1 ≠ 1 := by omega
          simp only [hne1, ↓reduceIte]
          rw [show k' + 1 + 1 - 1 = k' + 1 from by omega, show k' + 1 + 1 - 2 = k' from by omega,
            show k' + 1 + 1 + 1 - 1 = k' + 1 + 1 from by omega,
            show k' + 1 + 1 + 1 - 2 = k' + 1 from by omega,
            pow_succ (-1 : R) (k' + 1), pow_succ (1 + q) k']
          push_cast; ring
      · have hne1 : k + 2 ≠ 1 := by omega
        simp only [hne1, ↓reduceIte]
        have hxy_opt : (some x : Option V) ≠ some y := by simp [hne]
        have hnx_opt : (none : Option V) ≠ some x := by simp
        have hne_x (u : V') : (some u.val : Option V) ≠ some x :=
            fun h ↦ u.property (Option.some.inj h)
        have hne_none (u : V') : (some u.val : Option V) ≠ none := Option.some_ne_none _
        let B := T.qBorderedDistanceMatrix q a
        let B₁ := B.updateRow (some x) (B (some x) + (-q) • B (some y))
        let B₂ := B₁.updateCol (some x) (fun i ↦ B₁ i (some x) + (-q) • B₁ i (some y))
        let B₃ := B₂.updateRow none (B₂ none + (-1 : R) • B₂ (some x))
        let B₄ := B₃.updateCol none (fun i ↦ B₃ i none + (-1 : R) • B₃ i (some x))
        have hd1 : B₁.det = B.det := Matrix.det_updateRow_add_smul_self B hxy_opt (-q)
        have hd2 : B₂.det = B₁.det := Matrix.det_updateCol_add_smul_self B₁ hxy_opt (-q)
        have hd3 : B₃.det = B₂.det := Matrix.det_updateRow_add_smul_self B₂ hnx_opt (-1)
        have hd4 : B₄.det = B₃.det := Matrix.det_updateCol_add_smul_self B₃ hnx_opt (-1)
        let e : Unit ⊕ Option V' ≃ Option V :=
          { toFun := Sum.elim (fun _ ↦ none) (fun | none => some x | some u => some u.val)
            invFun := fun
              | none => Sum.inl ()
              | some v => if hv : v = x then Sum.inr none else Sum.inr (some ⟨v, hv⟩)
            left_inv := by
              rintro (⟨⟩ | (⟨⟩ | u))
              · rfl
              · simp
              · have hu : u.val ≠ x := u.property; simp [hu]
            right_inv := by
              rintro (_ | v)
              · rfl
              · by_cases hv : v = x <;> simp [hv] }
        let N := B₄.submatrix e e
        have he0 : e (Sum.inl ()) = none := rfl
        have he1 : e (Sum.inr none) = some x := rfl
        have he2 (w : V') : e (Sum.inr (some w)) = some w.val := rfl
        have hB₂_xx : B₂ (some x) (some x) = -2 * q := by
          have h1 : T.dist x y = 1 := dist_eq_one_iff_adj.mpr hxy
          have h2 : T.dist y x = 1 := dist_eq_one_iff_adj.mpr hxy.symm
          simp [B₂, B₁, B, h1, h2]; ring
        have hB₂_xnone : B₂ (some x) none = 1 - q := by
          dsimp only [B₂, B₁, B]
          rw [Matrix.updateCol_ne hnx_opt, Matrix.updateRow_self]; simp; ring
        have hB₂_nonex : B₂ none (some x) = 1 - q := by
          dsimp only [B₂, B₁, B]
          rw [Matrix.updateCol_self, Matrix.updateRow_ne hnx_opt]; simp; ring
        have hB₂_nonenone : B₂ none none = a := by
          dsimp only [B₂, B₁, B]
          rw [Matrix.updateCol_ne hnx_opt, Matrix.updateRow_ne hnx_opt]; simp
        have hB₂_noneu (u : V') : B₂ none (some u.val) = 1 := by
          dsimp only [B₂, B₁, B]
          rw [Matrix.updateCol_ne (hne_x u), Matrix.updateRow_ne hnx_opt]; simp
        have hB₂_xu (u : V') : B₂ (some x) (some u.val) = 1 := by
          dsimp only [B₂, B₁, B]
          rw [Matrix.updateCol_ne (hne_x u), Matrix.updateRow_self]; simpa using hstep_row u
        have hB₂_unone (u : V') : B₂ (some u.val) none = 1 := by
          dsimp only [B₂, B₁, B]
          rw [Matrix.updateCol_ne hnx_opt, Matrix.updateRow_ne (hne_x u)]; simp
        have hB₂_ux (u : V') : B₂ (some u.val) (some x) = 1 := by
          dsimp only [B₂, B₁, B]
          rw [Matrix.updateCol_self, Matrix.updateRow_ne (hne_x u)]; simpa using hstep_col u
        have hB₂_uv (u v : V') : B₂ (some u.val) (some v.val) = T'.qDistanceMatrix q u v := by
          dsimp only [B₂, B₁, B]
          rw [Matrix.updateCol_ne (hne_x v), Matrix.updateRow_ne (hne_x u)]
          simp [hdist_sub u v]
        have hB₃_nonenone : B₃ none none = a - (1 - q) := by
          simp [B₃, hB₂_nonenone, hB₂_xnone, sub_eq_add_neg]
        have hB₃_nonex : B₃ none (some x) = 1 + q := by
          simp [B₃, hB₂_nonex, hB₂_xx]; ring
        have hB₃_noneu (u : V') : B₃ none (some u.val) = 0 := by
          simp [B₃, hB₂_noneu u, hB₂_xu u]
        have hN_00 : N (Sum.inl ()) (Sum.inl ()) = a - 2 := by
          dsimp only [N, Matrix.submatrix_apply]; rw [he0]
          simp [B₄, hB₃_nonenone, hB₃_nonex]; ring
        have hN_01 : N (Sum.inl ()) (Sum.inr none) = 1 + q := by
          dsimp only [N, Matrix.submatrix_apply]; rw [he0, he1]
          dsimp only [B₄]; rw [Matrix.updateCol_ne hnx_opt.symm, hB₃_nonex]
        have hN_0u (w : V') : N (Sum.inl ()) (Sum.inr (some w)) = 0 := by
          dsimp only [N, Matrix.submatrix_apply]; rw [he0, he2]
          dsimp only [B₄]; rw [Matrix.updateCol_ne (hne_none w), hB₃_noneu w]
        have hN_10 : N (Sum.inr none) (Sum.inl ()) = 1 + q := by
          dsimp only [N, Matrix.submatrix_apply]; rw [he1, he0]
          simp [B₄, B₃, hB₂_xnone, hB₂_xx]; ring
        have hN_u0 (w : V') : N (Sum.inr (some w)) (Sum.inl ()) = 0 := by
          dsimp only [N, Matrix.submatrix_apply]; rw [he2, he0]
          simp [B₄, B₃, hB₂_unone w, hB₂_ux w]
        have hN_uv (u v : V') :
            N (Sum.inr (some u)) (Sum.inr (some v)) = T'.qDistanceMatrix q u v := by
          dsimp only [N, Matrix.submatrix_apply]; rw [he2, he2]
          simp only [B₄, B₃, Matrix.updateCol_ne (hne_none v), Matrix.updateRow_ne (hne_none u),
            hB₂_uv u v]
        have hN_sub : N.submatrix Sum.inr Sum.inr = T'.qBorderedDistanceMatrix q (-2 * q) := by
          ext (⟨⟩ | u) (⟨⟩ | v)
          · dsimp only [Matrix.submatrix_apply, N]; rw [he1]; simp [B₄, B₃, hB₂_xx]
          · dsimp only [Matrix.submatrix_apply, N]; rw [he1, he2]; simp [B₄, B₃, hB₂_xu v]
          · dsimp only [Matrix.submatrix_apply, N]; rw [he2, he1]; simp [B₄, B₃, hB₂_ux u]
          · exact hN_uv u v
        have hdet_N : N.det = (a - 2) * (T'.qBorderedDistanceMatrix q (-2 * q)).det -
            (1 + q) ^ 2 * (T'.qDistanceMatrix q).det := by
          have h := det_two_bordered_matrix N (T'.qDistanceMatrix q) (a - 2) (1 + q)
            hN_00 hN_01 hN_0u hN_10 hN_u0 hN_uv
          rwa [hN_sub] at h
        have hB_eq : B.det = N.det := by
          rw [← hd1, ← hd2, ← hd3, ← hd4, ← Matrix.det_submatrix_equiv_self e B₄]
        rw [hB_eq, hdet_N]
        cases k with
        | zero =>
          let v₀' : V' := hT'.connected.nonempty.some
          have hdet_T' : (T'.qDistanceMatrix q).det = 0 := by
            rw [Matrix.det_eq_elem_of_card_eq_one hcard' v₀', qDistanceMatrix_self]
          have hB'_eq : (T'.qBorderedDistanceMatrix q (-2 * q)).det = -1 := by
            simpa using hih.2 (-2 * q)
          rw [hB'_eq, hdet_T']; simp; ring
        | succ k' =>
          have hne1' : k' + 1 + 1 ≠ 1 := by omega
          have hB'_eq := hih.2 (-2 * q)
          simp only [hne1', ↓reduceIte] at hB'_eq
          have hQ'_eq := hih.1 (by omega)
          rw [hB'_eq, hQ'_eq]
          rw [show k' + 1 + 1 - 1 = k' + 1 from by omega, show k' + 1 + 1 - 2 = k' from by omega,
            show k' + 1 + 1 + 1 - 1 = k' + 1 + 1 from by omega,
            show k' + 1 + 1 + 1 - 2 = k' + 1 from by omega,
            pow_succ (-1 : R) (k' + 1), pow_succ (1 + q) k']
          push_cast; ring

/-- **Bordered `q`-distance determinant on a 1-vertex tree**: `-1`. -/
theorem IsTree.det_qBorderedDistanceMatrix_of_subsingleton {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] [Subsingleton V] {T : SimpleGraph V} (hT : T.IsTree)
    (q a : R) :
    (T.qBorderedDistanceMatrix q a).det = -1 := by
  have : Nonempty V := hT.connected.nonempty
  have hcard : Fintype.card V = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨hT.connected.nonempty.some, fun y ↦ Subsingleton.elim y _⟩
  have h := (det_qDistanceMatrix_aux q 1 hcard hT).2 a
  simpa using h

/-- **Bordered `q`-distance determinant of a finite tree on at least 2 vertices**. -/
theorem IsTree.det_qBorderedDistanceMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (q a : R) :
    (T.qBorderedDistanceMatrix q a).det =
      (-1) ^ (Fintype.card V - 1) * (1 + q) ^ (Fintype.card V - 2) *
        (((Fintype.card V : R) - 1) * (a - 2) + ((Fintype.card V : R) - 2) * (1 + q)) := by
  have hne : Fintype.card V ≠ 1 := (Fintype.one_lt_card_iff_nontrivial.mpr ‹_›).ne'
  have h := (det_qDistanceMatrix_aux q (Fintype.card V) rfl hT).2 a
  simpa [hne] using h

/-- **Degenerate `q`-distance determinant on a 1-vertex tree**: `0`. -/
theorem IsTree.det_qDistanceMatrix_of_subsingleton {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Subsingleton V] {T : SimpleGraph V} (hT : T.IsTree) (q : R) :
    (T.qDistanceMatrix q).det = 0 := by
  have : Nonempty V := hT.connected.nonempty
  rw [Matrix.det_eq_elem_of_subsingleton _ hT.connected.nonempty.some, qDistanceMatrix_self]

/-- **Bapat–Lal–Pati / Yan–Yeh `q`-distance determinant formula for finite trees**: over any
commutative ring `R`, for every tree `T` on at least `2` vertices,
`(T.qDistanceMatrix q).det = (-1) ^ (|V| - 1) * (|V| - 1) * (1 + q) ^ (|V| - 2)`. -/
theorem IsTree.det_qDistanceMatrix {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) (q : R) :
    (T.qDistanceMatrix q).det =
      (-1) ^ (Fintype.card V - 1) * ((Fintype.card V : R) - 1) *
        (1 + q) ^ (Fintype.card V - 2) :=
  (det_qDistanceMatrix_aux q (Fintype.card V) rfl hT).1 Fintype.one_lt_card

/-- Integer-power field form of the `q`-distance determinant formula for finite trees, valid for
every nonempty finite tree (including `|V| = 1`) whenever `1 + q ≠ 0`. -/
theorem IsTree.det_qDistanceMatrix_zpow {V K : Type*} [Fintype V] [DecidableEq V] [Field K]
    {T : SimpleGraph V} (hT : T.IsTree) {q : K} (hq : 1 + q ≠ 0) :
    (T.qDistanceMatrix q).det =
      (-1) ^ (Fintype.card V - 1) * ((Fintype.card V : K) - 1) *
        (1 + q) ^ ((Fintype.card V : ℤ) - 2) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have : Nonempty V := hT.connected.nonempty
    have hcard : Fintype.card V = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨hT.connected.nonempty.some, fun y ↦ Subsingleton.elim y _⟩
    apply mul_right_cancel₀ hq
    rw [hT.det_qDistanceMatrix_of_subsingleton q, zero_mul, hcard, mul_assoc, ← zpow_add_one₀ hq]
    simp
  · rw [hT.det_qDistanceMatrix q]
    have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    have hexp : (Fintype.card V : ℤ) - 2 = ((Fintype.card V - 2 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]

/-- **Graham–Pollak theorem on a 1-vertex tree**: `(T.distanceMatrix R).det = 0`. -/
theorem IsTree.det_distanceMatrix_of_subsingleton {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] [Subsingleton V] {T : SimpleGraph V} (hT : T.IsTree) :
    (T.distanceMatrix R).det = 0 := by
  rw [← T.qDistanceMatrix_one]
  exact hT.det_qDistanceMatrix_of_subsingleton 1

/-- **Graham–Pollak determinant formula for finite trees**: over any commutative ring `R`,
for every tree `T` on at least `2` vertices,
`(T.distanceMatrix R).det = (-1) ^ (|V| - 1) * (|V| - 1) * 2 ^ (|V| - 2)`. -/
theorem IsTree.det_distanceMatrix {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    [Nontrivial V] {T : SimpleGraph V} (hT : T.IsTree) :
    (T.distanceMatrix R).det =
      (-1) ^ (Fintype.card V - 1) * ((Fintype.card V : R) - 1) *
        (2 : R) ^ (Fintype.card V - 2) := by
  rw [← T.qDistanceMatrix_one, hT.det_qDistanceMatrix (1 : R), one_add_one_eq_two]

end TreeDeterminants

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Exponential distance determinant of `pathGraph 2` (`K₂`) equals `1 - q ^ 2`. -/
theorem det_expDistanceMatrix_pathGraph_two {R : Type*} [CommRing R] (q : R) :
    ((pathGraph 2).expDistanceMatrix q).det = 1 - q ^ 2 := by
  rw [(isTree_pathGraph_add_one 1).det_expDistanceMatrix q, Fintype.card_fin]
  simp

/-- `q`-distance determinant of `pathGraph 2` (`K₂`) equals `-1`. -/
theorem det_qDistanceMatrix_pathGraph_two {R : Type*} [CommRing R] (q : R) :
    ((pathGraph 2).qDistanceMatrix q).det = -1 := by
  rw [(isTree_pathGraph_add_one 1).det_qDistanceMatrix q, Fintype.card_fin]
  norm_num

/-- Exponential distance determinant of `pathGraph 3` equals `(1 - q ^ 2) ^ 2`. -/
theorem det_expDistanceMatrix_pathGraph_three {R : Type*} [CommRing R] (q : R) :
    ((pathGraph 3).expDistanceMatrix q).det = (1 - q ^ 2) ^ 2 := by
  rw [(isTree_pathGraph_add_one 2).det_expDistanceMatrix q, Fintype.card_fin]

/-- `q`-distance determinant of `pathGraph 3` equals `2 * (1 + q)`. -/
theorem det_qDistanceMatrix_pathGraph_three {R : Type*} [CommRing R] (q : R) :
    ((pathGraph 3).qDistanceMatrix q).det = 2 * (1 + q) := by
  rw [(isTree_pathGraph_add_one 2).det_qDistanceMatrix q, Fintype.card_fin]
  norm_num

/-- Exponential distance determinant of `pathGraph 4` equals `(1 - q ^ 2) ^ 3`. -/
theorem det_expDistanceMatrix_pathGraph_four {R : Type*} [CommRing R] (q : R) :
    ((pathGraph 4).expDistanceMatrix q).det = (1 - q ^ 2) ^ 3 := by
  rw [(isTree_pathGraph_add_one 3).det_expDistanceMatrix q, Fintype.card_fin]

/-- `q`-distance determinant of `pathGraph 4` equals `-3 * (1 + q) ^ 2`. -/
theorem det_qDistanceMatrix_pathGraph_four {R : Type*} [CommRing R] (q : R) :
    ((pathGraph 4).qDistanceMatrix q).det = -3 * (1 + q) ^ 2 := by
  rw [(isTree_pathGraph_add_one 3).det_qDistanceMatrix q, Fintype.card_fin]
  norm_num

/-- Exponential distance determinant of the complete graph `K₃` on `Fin 3`:
`((⊤ : SimpleGraph (Fin 3)).expDistanceMatrix q).det = (1 + 2 * q) * (1 - q) ^ 2`. -/
theorem det_expDistanceMatrix_top_fin_three {R : Type*} [CommRing R] (q : R) :
    ((⊤ : SimpleGraph (Fin 3)).expDistanceMatrix q).det = (1 + 2 * q) * (1 - q) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [expDistanceMatrix_apply, dist_top]
  norm_num
  ring

/-- `q`-distance determinant of the complete graph `K₃` on `Fin 3`: `2` (independent of `q`). -/
theorem det_qDistanceMatrix_top_fin_three {R : Type*} [CommRing R] (q : R) :
    ((⊤ : SimpleGraph (Fin 3)).qDistanceMatrix q).det = 2 := by
  rw [Matrix.det_fin_three]
  simp only [qDistanceMatrix_apply, dist_top]
  norm_num

/-- Sharpness counterexample showing acyclicity (`IsTree`) is essential for
`IsTree.det_expDistanceMatrix`: on the connected non-tree `K₃` at `q = 2` over `ℤ`,
`det E_2(K₃) = 5 ≠ 9 = (1 - 2 ^ 2) ^ 2`. -/
theorem det_expDistanceMatrix_top_fin_three_ne :
    ((⊤ : SimpleGraph (Fin 3)).expDistanceMatrix (2 : ℤ)).det ≠
      (1 - (2 : ℤ) ^ 2) ^ (Fintype.card (Fin 3) - 1) := by
  rw [det_expDistanceMatrix_top_fin_three, Fintype.card_fin]
  norm_num

/-- Sharpness counterexample showing acyclicity (`IsTree`) is essential for
`IsTree.det_qDistanceMatrix`: on the connected non-tree `K₃` at `q = 1` over `ℤ`,
`det D_1(K₃) = 2 ≠ 4 = (-1) ^ 2 * (3 - 1) * (1 + 1) ^ 1`. -/
theorem det_qDistanceMatrix_top_fin_three_ne :
    ((⊤ : SimpleGraph (Fin 3)).qDistanceMatrix (1 : ℤ)).det ≠
      (-1) ^ (Fintype.card (Fin 3) - 1) * ((Fintype.card (Fin 3) : ℤ) - 1) *
        (1 + (1 : ℤ)) ^ (Fintype.card (Fin 3) - 2) := by
  rw [det_qDistanceMatrix_top_fin_three, Fintype.card_fin]
  norm_num

end Witnesses

end SimpleGraph
