module

public import PaperLib.Probability.RandomMatrixUniversality.HighMomentLDI
public import PaperLib.Probability.RandomMatrixUniversality.IsotropicSemicircleStability

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Measurability, Independence, and High-Moment LDI Bounds for Wigner Resolvents

Foundations (under standard Lean axioms) for the local semicircle law on asymptotic generalized
Wigner matrices:
1. Measurability of `minorResolvent (H ω) T z` and independence of rows/pairs of rows from
   deleted-minor resolvents via `iIndepFun.indepFun_finset`.
2. Deterministic Schur self-consistent identities, Ward identities, AM-GM rank-one bounds, and
   upper-half-plane Lipschitz estimates for `resolventTransform (semicircleReal 0 1)`.
3. Self-normalized high-moment LDI tail bounds for single entries, diagonal averages, diagonal
   Schur fluctuations `diagFluct`, and off-diagonal bilinear forms `offDiagBilinear`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Measurability and independence of multi-minor resolvents -/

section MinorIndependence

variable {N : ℕ}

/-- Canonical upper-triangular index type `{ij : Fin N × Fin N // ij.1 ≤ ij.2}`. -/
abbrev IsoUIdx (N : ℕ) := {ij : Fin N × Fin N // ij.1 ≤ ij.2}

/-- Canonical map sending an unordered pair `(i, j)` to its upper-triangular representative. -/
def isoUPair (i j : Fin N) : IsoUIdx N :=
  if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), (not_le.mp h).le⟩

theorem iso_upperPair_of_le {i j : Fin N} (h : i ≤ j) : isoUPair i j = ⟨(i, j), h⟩ := by
  simp [isoUPair, h]

theorem iso_upperPair_of_lt {i j : Fin N} (h : j < i) : isoUPair i j = ⟨(j, i), h.le⟩ := by
  simp [isoUPair, not_le.mpr h]

@[simp] theorem upperPair_self (i : Fin N) : isoUPair i i = ⟨(i, i), le_rfl⟩ := by
  simp [isoUPair]

/-- For Hermitian `A`, every entry `A i j` is determined by the upper-triangular entry at
`isoUPair i j`. -/
theorem isHermitian_apply_eq_upperPair {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (i j : Fin N) :
    A i j =
      if i ≤ j then A (isoUPair i j).val.1 (isoUPair i j).val.2
      else star (A (isoUPair i j).val.1 (isoUPair i j).val.2) := by
  by_cases h : i ≤ j
  · simp [h, iso_upperPair_of_le h]
  · have hlt : j < i := not_le.mp h
    simp only [h, ↓reduceIte, iso_upperPair_of_lt hlt]
    exact (hA.apply i j).symm

/-- Upper-triangular indices with both endpoints outside `T`. -/
def upperDisjointSet (T : Finset (Fin N)) : Finset (IsoUIdx N) :=
  Finset.univ.filter fun p ↦ p.val.1 ∉ T ∧ p.val.2 ∉ T

/-- Upper-triangular indices connecting `i` to vertices outside `insert i T`. -/
def upperRowSet (T : Finset (Fin N)) (i : Fin N) : Finset (IsoUIdx N) :=
  Finset.univ.filter fun p ↦
    (p.val.1 = i ∧ p.val.2 ∉ insert i T) ∨ (p.val.2 = i ∧ p.val.1 ∉ insert i T)

theorem upperPair_mem_upperDisjointSet {T : Finset (Fin N)} {i j : Fin N}
    (hi : i ∉ T) (hj : j ∉ T) : isoUPair i j ∈ upperDisjointSet T := by
  rw [upperDisjointSet, Finset.mem_filter]
  by_cases h : i ≤ j
  · simp [iso_upperPair_of_le h, hi, hj]
  · simp [iso_upperPair_of_lt (not_le.mp h), hi, hj]

theorem upperPair_mem_upperRowSet {T : Finset (Fin N)} {i j : Fin N}
    (hj : j ∉ insert i T) : isoUPair i j ∈ upperRowSet T i := by
  rw [upperRowSet, Finset.mem_filter]
  by_cases h : i ≤ j
  · simp [iso_upperPair_of_le h, hj]
  · simp [iso_upperPair_of_lt (not_le.mp h), hj]

theorem disjoint_upperRowSet_upperDisjointSet (T : Finset (Fin N)) (i : Fin N) :
    Disjoint (upperRowSet T i) (upperDisjointSet (insert i T)) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [upperRowSet, Finset.mem_filter] at hp1
  rw [upperDisjointSet, Finset.mem_filter] at hp2
  rcases hp1.2 with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact hp2.2.1 (h1 ▸ Finset.mem_insert_self i T)
  · exact hp2.2.2 (h2 ▸ Finset.mem_insert_self i T)

/-- Deterministic measurable reconstruction of `minorResolvent A T z` from the upper-triangular
entries on `upperDisjointSet T`. -/
def minorResolventOfUpper (T : Finset (Fin N)) (z : ℂ)
    (u : {p : IsoUIdx N // p ∈ upperDisjointSet T} → ℂ) (i j : Fin N) : ℂ :=
  if hi : i ∉ T then
    if hj : j ∉ T then
      (Matrix.of fun (a b : {x : Fin N // x ∉ T}) ↦
        (if a.val ≤ b.val then u ⟨isoUPair a.val b.val, upperPair_mem_upperDisjointSet a.property
            b.property⟩
          else star (u ⟨isoUPair a.val b.val, upperPair_mem_upperDisjointSet a.property
              b.property⟩)) -
        if a = b then z else 0)⁻¹ ⟨i, hi⟩ ⟨j, hj⟩
    else 0
  else 0

theorem measurable_minorResolventOfUpper (T : Finset (Fin N)) (z : ℂ) :
    Measurable (minorResolventOfUpper T z) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  dsimp only [minorResolventOfUpper]
  by_cases hi : i ∉ T
  · by_cases hj : j ∉ T
    · simp only [hi, hj]
      refine ((Matrix.measurable_iff.mp
        (TauCeti.measurable_matrix_inv (m := {x : Fin N // x ∉ T}) (𝕜 := ℂ)))
        ⟨i, hi⟩ ⟨j, hj⟩).comp ?_
      rw [Matrix.measurable_iff]
      intro a b
      refine Measurable.sub ?_ measurable_const
      split_ifs
      · exact measurable_pi_apply _
      · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _)
    · simp only [hi, hj, ↓reduceDIte]
      exact measurable_const
  · simp only [hi, ↓reduceDIte]
    exact measurable_const

theorem minorResolvent_eq_minorResolventOfUpper {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (T : Finset (Fin N)) (z : ℂ) :
    (fun i j ↦ minorResolvent A T z i j) =
      minorResolventOfUpper T z
        (fun p : {p : IsoUIdx N // p ∈ upperDisjointSet T} ↦ A p.val.val.1 p.val.val.2) := by
  ext i j
  dsimp only [minorResolventOfUpper]
  by_cases hi : i ∉ T
  · by_cases hj : j ∉ T
    · simp only [hi, hj, minorResolvent_apply_of_notMem A T z hi hj]
      have hmat : minorSubmatrix A T - z • 1 =
          Matrix.of fun (a b : {x : Fin N // x ∉ T}) ↦
            (if a.val ≤ b.val then A (isoUPair a.val b.val).val.1 (isoUPair a.val b.val).val.2
              else star (A (isoUPair a.val b.val).val.1 (isoUPair a.val b.val).val.2)) -
            if a = b then z else 0 := by
        ext a b
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero, Matrix.of_apply, minorSubmatrix_apply]
        congr 1
        exact isHermitian_apply_eq_upperPair hA a.val b.val
      rw [hmat]; rfl
    · push Not at hj
      simp [hi, hj, minorResolvent_apply_of_mem_right A T z i hj]
  · push Not at hi
    simp [hi, minorResolvent_apply_of_mem_left A T z hi j]

section WignerIndep

variable {Ω : Type*} [MeasurableSpace Ω] {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
  {c₁ c₂ c₃ : ℝ}

/-- Measurability of `fun ω i j ↦ minorResolvent (H ω) T z i j` for Wigner matrices. -/
theorem measurable_minorResolvent_of_wigner (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (T : Finset (Fin N)) (z : ℂ) :
    Measurable fun ω i j ↦ minorResolvent (H ω) T z i j := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have heq : (fun ω i j ↦ minorResolvent (H ω) T z i j) =
      fun ω ↦ minorResolventOfUpper T z (fun p ↦ H ω p.val.val.1 p.val.val.2) :=
    funext fun ω ↦ minorResolvent_eq_minorResolventOfUpper (hW.isHermitian ω) T z
  rw [heq]
  exact (measurable_minorResolventOfUpper T z).comp
    (Measurable.of_eval fun p ↦ hWd.2.2.2.2.1 p.val.val.1 p.val.val.2)

/-- Mutual independence of the diagonal entries `H_{ii}` (`i : Fin N`). -/
theorem iIndepFun_diag_of_wigner (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) :
    iIndepFun (fun (i : Fin N) (ω : Ω) ↦ H ω i i) P := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hinj : Function.Injective (fun i : Fin N ↦ (⟨(i, i), le_rfl⟩ : IsoUIdx N)) := by
    intro a b h; exact congr_arg (fun p : IsoUIdx N ↦ p.val.1) h
  exact hWd.2.2.2.2.2.1.precomp hinj

/-- Mutual independence of entries `H ω a.1 i` across `a ∉ insert i T`. -/
theorem iIndepFun_col_of_wigner (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (T : Finset (Fin N)) (i : Fin N) :
    iIndepFun (fun (a : {x : Fin N // x ∉ insert i T}) (ω : Ω) ↦ H ω a.val i) P := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  let g : {x : Fin N // x ∉ insert i T} → IsoUIdx N := fun a ↦ isoUPair a.val i
  have hinj : Function.Injective g := by
    intro a b hab
    have ha : a.val ≠ i := fun h ↦ a.property (Finset.mem_insert.mpr (Or.inl h))
    have hb : b.val ≠ i := fun h ↦ b.property (Finset.mem_insert.mpr (Or.inl h))
    apply Subtype.ext
    dsimp [g, isoUPair] at hab
    split_ifs at hab with h1 h2 h2
    · exact congr_arg (fun p : IsoUIdx N ↦ p.val.1) hab
    · exact absurd (congr_arg (fun p : IsoUIdx N ↦ p.val.1) hab) ha
    · exact absurd (congr_arg (fun p : IsoUIdx N ↦ p.val.1) hab).symm hb
    · exact congr_arg (fun p : IsoUIdx N ↦ p.val.2) hab
  have hbase := hWd.2.2.2.2.2.1.precomp hinj
  let φ : {x : Fin N // x ∉ insert i T} → ℂ → ℂ :=
    fun a x ↦ if a.val ≤ i then x else star x
  have hφ : ∀ a, Measurable (φ a) := fun a ↦ by
    dsimp [φ]; split_ifs
    · exact measurable_id
    · exact Complex.continuous_conj.measurable
  have hcomp := hbase.comp φ hφ
  refine hcomp.congr fun a ↦ Eventually.of_forall fun ω ↦ ?_
  dsimp [φ, g]
  have h := isHermitian_apply_eq_upperPair (hW.isHermitian ω) a.val i
  split_ifs at h ⊢ <;> exact h.symm

/-- Independence of column `a ↦ H ω a.1 i` (`a ∉ insert i T`) from `G^{(insert i T)}(z)`. -/
theorem indepFun_col_minorResolvent_of_wigner (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (T : Finset (Fin N)) (i : Fin N) (z : ℂ) :
    IndepFun (fun ω (a : {x : Fin N // x ∉ insert i T}) ↦ H ω a.val i)
      (fun ω r s ↦ minorResolvent (H ω) (insert i T) z r s) P := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hind := hWd.2.2.2.2.2.1.indepFun_finset (upperRowSet T i) (upperDisjointSet (insert i T))
    (disjoint_upperRowSet_upperDisjointSet T i) (fun p ↦ hWd.2.2.2.2.1 p.val.1 p.val.2)
  let fL : ({p : IsoUIdx N // p ∈ upperRowSet T i} → ℂ) →
      ({x : Fin N // x ∉ insert i T} → ℂ) := fun u a ↦
    if h : a.val ≤ i then u ⟨isoUPair a.val i, by
      have ha : a.val ≠ i ∧ a.val ∉ T := by simpa [Finset.mem_insert, not_or] using a.property
      rw [iso_upperPair_of_le h]
      simp [upperRowSet, ha.1, ha.2]⟩
    else star (u ⟨isoUPair a.val i, by
      have ha : a.val ≠ i ∧ a.val ∉ T := by simpa [Finset.mem_insert, not_or] using a.property
      rw [iso_upperPair_of_lt (not_le.mp h)]
      simp [upperRowSet, ha.1, ha.2]⟩)
  have hfL : Measurable fL := by
    refine Measurable.of_eval fun a ↦ ?_
    dsimp [fL]; split_ifs
    · exact measurable_pi_apply _
    · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _)
  have hcomp := hind.comp hfL (measurable_minorResolventOfUpper (insert i T) z)
  have heqL :
      (fL ∘ fun ω (p : {p : IsoUIdx N // p ∈ upperRowSet T i}) ↦ H ω p.val.val.1 p.val.val.2) =
        fun ω (a : {x : Fin N // x ∉ insert i T}) ↦ H ω a.val i := by
    ext ω a; dsimp [fL]
    have h := isHermitian_apply_eq_upperPair (hW.isHermitian ω) a.val i
    split_ifs at h ⊢ <;> exact h.symm
  have heqR : (minorResolventOfUpper (insert i T) z ∘
      fun ω (p : {p : IsoUIdx N // p ∈ upperDisjointSet (insert i T)}) ↦
        H ω p.val.val.1 p.val.val.2) =
      fun ω r s ↦ minorResolvent (H ω) (insert i T) z r s :=
    funext fun ω ↦
      (minorResolvent_eq_minorResolventOfUpper (hW.isHermitian ω) (insert i T) z).symm
  rwa [heqL, heqR] at hcomp

/-- Joint mutual independence of two columns `a ↦ H ω a.1 i` and `b ↦ H ω b.1 j` for `i ≠ j`
over `a, b ∉ insert j (insert i T)`. -/
theorem iIndepFun_two_cols_of_wigner (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (T : Finset (Fin N)) {i j : Fin N} (hij : i ≠ j) :
    iIndepFun (Sum.elim
      (fun (a : {x : Fin N // x ∉ insert j (insert i T)}) (ω : Ω) ↦ H ω a.val i)
      (fun (b : {x : Fin N // x ∉ insert j (insert i T)}) (ω : Ω) ↦ H ω b.val j)) P := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  let U := insert j (insert i T)
  let g : {x : Fin N // x ∉ U} ⊕ {x : Fin N // x ∉ U} → IsoUIdx N :=
    Sum.elim (fun a ↦ isoUPair a.val i) (fun b ↦ isoUPair b.val j)
  have hne (x : {x : Fin N // x ∉ U}) : x.val ≠ i ∧ x.val ≠ j :=
    ⟨fun h ↦ x.property (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h))),
      fun h ↦ x.property (Finset.mem_insert.mpr (Or.inl h))⟩
  have hinj : Function.Injective g := by
    intro s₁ s₂ hs
    cases s₁ with
    | inl a =>
      cases s₂ with
      | inl b =>
        congr 1; apply Subtype.ext
        dsimp [g, isoUPair] at hs; split_ifs at hs
        · exact congr_arg (fun p : IsoUIdx N ↦ p.val.1) hs
        · exact absurd (congr_arg (fun p : IsoUIdx N ↦ p.val.1) hs) (hne a).1
        · exact absurd (congr_arg (fun p : IsoUIdx N ↦ p.val.1) hs).symm (hne b).1
        · exact congr_arg (fun p : IsoUIdx N ↦ p.val.2) hs
      | inr b =>
        exfalso; dsimp [g, isoUPair] at hs; split_ifs at hs
        · exact hij (congr_arg (fun p : IsoUIdx N ↦ p.val.2) hs)
        · exact (hne a).2 (congr_arg (fun p : IsoUIdx N ↦ p.val.1) hs)
        · exact (hne b).1 (congr_arg (fun p : IsoUIdx N ↦ p.val.1) hs).symm
        · exact hij (congr_arg (fun p : IsoUIdx N ↦ p.val.1) hs)
    | inr a =>
      cases s₂ with
      | inl b =>
        exfalso; dsimp [g, isoUPair] at hs; split_ifs at hs
        · exact hij (congr_arg (fun p : IsoUIdx N ↦ p.val.2) hs).symm
        · exact (hne a).1 (congr_arg (fun p : IsoUIdx N ↦ p.val.1) hs)
        · exact (hne b).2 (congr_arg (fun p : IsoUIdx N ↦ p.val.1) hs).symm
        · exact hij (congr_arg (fun p : IsoUIdx N ↦ p.val.1) hs).symm
      | inr b =>
        congr 1; apply Subtype.ext
        dsimp [g, isoUPair] at hs; split_ifs at hs
        · exact congr_arg (fun p : IsoUIdx N ↦ p.val.1) hs
        · exact absurd (congr_arg (fun p : IsoUIdx N ↦ p.val.1) hs) (hne a).2
        · exact absurd (congr_arg (fun p : IsoUIdx N ↦ p.val.1) hs).symm (hne b).2
        · exact congr_arg (fun p : IsoUIdx N ↦ p.val.2) hs
  have hbase := hWd.2.2.2.2.2.1.precomp hinj
  let φ : {x : Fin N // x ∉ U} ⊕ {x : Fin N // x ∉ U} → ℂ → ℂ :=
    Sum.elim (fun a x ↦ if a.val ≤ i then x else star x)
      (fun b x ↦ if b.val ≤ j then x else star x)
  have hφ : ∀ s, Measurable (φ s) := fun s ↦ by
    cases s <;>
      (dsimp [φ]; split_ifs <;>
        [exact measurable_id; exact Complex.continuous_conj.measurable])
  refine (hbase.comp φ hφ).congr fun s ↦ Eventually.of_forall fun ω ↦ ?_
  cases s with
  | inl a =>
    dsimp [φ, g]
    have h := isHermitian_apply_eq_upperPair (hW.isHermitian ω) a.val i
    split_ifs at h ⊢ <;> exact h.symm
  | inr b =>
    dsimp [φ, g]
    have h := isHermitian_apply_eq_upperPair (hW.isHermitian ω) b.val j
    split_ifs at h ⊢ <;> exact h.symm

/-- Independence of columns `a ↦ H ω a.1 i`, `b ↦ H ω b.1 j` from
`G^{(insert j (insert i T))}(z)`. -/
theorem indepFun_two_cols_minorResolvent_of_wigner
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (T : Finset (Fin N)) {i j : Fin N}
    (z : ℂ) :
    let U := insert j (insert i T)
    IndepFun
      (fun ω (s : {x : Fin N // x ∉ U} ⊕ {x : Fin N // x ∉ U}) ↦
        Sum.elim (fun a ω' ↦ H ω' a.val i) (fun b ω' ↦ H ω' b.val j) s ω)
      (fun ω r s ↦ minorResolvent (H ω) U z r s) P := by
  intro U
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  let A : Finset (IsoUIdx N) := upperRowSet (insert j T) i ∪ upperRowSet (insert i T) j
  have hdisj : Disjoint A (upperDisjointSet U) := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · have hsub : upperDisjointSet U ⊆ upperDisjointSet (insert i (insert j T)) := by
        intro p hp; simp only [upperDisjointSet, Finset.mem_filter, U] at hp ⊢
        refine ⟨hp.1, fun hm ↦ ?_, fun hm ↦ ?_⟩
        · exact hp.2.1 (by rwa [Finset.insert_comm])
        · exact hp.2.2 (by rwa [Finset.insert_comm])
      exact (disjoint_upperRowSet_upperDisjointSet (insert j T) i).mono_right hsub
    · exact disjoint_upperRowSet_upperDisjointSet (insert i T) j
  have hind := hWd.2.2.2.2.2.1.indepFun_finset A (upperDisjointSet U) hdisj
    (fun p ↦ hWd.2.2.2.2.1 p.val.1 p.val.2)
  have hmemL (a : {x : Fin N // x ∉ U}) : isoUPair a.val i ∈ A := by
    refine Finset.mem_union_left _ ?_
    have ha : a.val ≠ j ∧ a.val ≠ i ∧ a.val ∉ T := by
      simpa [U, Finset.mem_insert, not_or] using a.property
    by_cases h : a.val ≤ i
    · rw [iso_upperPair_of_le h]; simp [upperRowSet, ha.1, ha.2.1, ha.2.2]
    · rw [iso_upperPair_of_lt (not_le.mp h)]; simp [upperRowSet, ha.1, ha.2.1, ha.2.2]
  have hmemR (b : {x : Fin N // x ∉ U}) : isoUPair b.val j ∈ A := by
    refine Finset.mem_union_right _ ?_
    have hb : b.val ≠ j ∧ b.val ≠ i ∧ b.val ∉ T := by
      simpa [U, Finset.mem_insert, not_or] using b.property
    by_cases h : b.val ≤ j
    · rw [iso_upperPair_of_le h]; simp [upperRowSet, hb.1, hb.2.1, hb.2.2]
    · rw [iso_upperPair_of_lt (not_le.mp h)]; simp [upperRowSet, hb.1, hb.2.1, hb.2.2]
  let fL : ({p : IsoUIdx N // p ∈ A} → ℂ) →
      ({x : Fin N // x ∉ U} ⊕ {x : Fin N // x ∉ U} → ℂ) := fun u s ↦
    match s with
    | Sum.inl a => if a.val ≤ i then u ⟨isoUPair a.val i, hmemL a⟩
        else star (u ⟨isoUPair a.val i, hmemL a⟩)
    | Sum.inr b => if b.val ≤ j then u ⟨isoUPair b.val j, hmemR b⟩
        else star (u ⟨isoUPair b.val j, hmemR b⟩)
  have hfL : Measurable fL := by
    refine Measurable.of_eval fun s ↦ ?_
    cases s <;>
      (dsimp [fL]; split_ifs <;>
        [exact measurable_pi_apply _;
         exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _)])
  have hcomp := hind.comp hfL (measurable_minorResolventOfUpper U z)
  have heqL : (fL ∘ fun ω (p : {p : IsoUIdx N // p ∈ A}) ↦ H ω p.val.val.1 p.val.val.2) =
      fun ω s ↦ Sum.elim (fun a ω' ↦ H ω' a.val i) (fun b ω' ↦ H ω' b.val j) s ω := by
    ext ω s; cases s with
    | inl a =>
      dsimp [fL]; have h := isHermitian_apply_eq_upperPair (hW.isHermitian ω) a.val i
      split_ifs at h ⊢ <;> exact h.symm
    | inr b =>
      dsimp [fL]; have h := isHermitian_apply_eq_upperPair (hW.isHermitian ω) b.val j
      split_ifs at h ⊢ <;> exact h.symm
  have heqR : (minorResolventOfUpper U z ∘
      fun ω (p : {p : IsoUIdx N // p ∈ upperDisjointSet U}) ↦ H ω p.val.val.1 p.val.val.2) =
      fun ω r s ↦ minorResolvent (H ω) U z r s :=
    funext fun ω ↦ (minorResolvent_eq_minorResolventOfUpper (hW.isHermitian ω) U z).symm
  rwa [heqL, heqR] at hcomp

end WignerIndep

end MinorIndependence

/-! ### Deterministic Schur identities, rank-one bounds, and Lipschitz estimates -/

section DeterministicSchur

variable {N : ℕ}

/-- Entrywise variance `S_{ij} = E[‖H_{ij}‖²]` of a random matrix `H`. -/
def wignerEntryVar {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (i j : Fin N) : ℝ :=
  ∫ ω, ‖H ω i j‖ ^ 2 ∂P

theorem wignerEntryVar_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (i j : Fin N) :
    wignerEntryVar H P i j = ∫ ω, ‖H ω i j‖ ^ 2 ∂P := by rfl

theorem wignerEntryVar_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) (i j : Fin N) :
    0 ≤ wignerEntryVar H P i j :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem wignerEntryVar_symm {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (i j : Fin N) :
    wignerEntryVar H P i j = wignerEntryVar H P j i := by
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have h := (hW.isHermitian ω).apply j i
  rw [← h, norm_star]

/-- Diagonal Schur fluctuation
`Z^{(T)}_i = ∑_{a,b} H_{ia} G^{(iT)}_{ab} H_{bi} - ∑_a S_{ia} G^{(iT)}_{aa}`. -/
def diagFluct {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (T : Finset (Fin N)) (z : ℂ) (i : Fin N) (ω : Ω) : ℂ :=
  (∑ a : Fin N, ∑ b : Fin N,
    H ω i a * minorResolvent (H ω) (insert i T) z a b * H ω b i) -
  ∑ a : Fin N, (wignerEntryVar H P i a : ℂ) * minorResolvent (H ω) (insert i T) z a a

theorem diagFluct_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (T : Finset (Fin N)) (z : ℂ) (i : Fin N) (ω : Ω) :
    diagFluct H P T z i ω =
      (∑ a : Fin N, ∑ b : Fin N,
        H ω i a * minorResolvent (H ω) (insert i T) z a b * H ω b i) -
      ∑ a : Fin N, (wignerEntryVar H P i a : ℂ) * minorResolvent (H ω) (insert i T) z a a := by
  rfl

/-- Off-diagonal bilinear form `∑_{a,b} H_{ia} G^{(ijT)}_{ab} H_{bj}`. -/
def offDiagBilinear {Ω : Type*}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (T : Finset (Fin N)) (z : ℂ) (i j : Fin N) (ω : Ω) : ℂ :=
  ∑ a : Fin N, ∑ b : Fin N,
    H ω i a * minorResolvent (H ω) (insert j (insert i T)) z a b * H ω b j

theorem offDiagBilinear_def {Ω : Type*}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (T : Finset (Fin N)) (z : ℂ) (i j : Fin N) (ω : Ω) :
    offDiagBilinear H T z i j ω =
      ∑ a : Fin N, ∑ b : Fin N,
        H ω i a * minorResolvent (H ω) (insert j (insert i T)) z a b * H ω b j := by rfl

/-- Rank-one Schur difference `∑_j S_{ij} (G^{(T)}_{jj} - G^{(iT)}_{jj})`. -/
def rankOneError {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (T : Finset (Fin N)) (z : ℂ) (i : Fin N) (ω : Ω) : ℂ :=
  ∑ j : Fin N, (wignerEntryVar H P i j : ℂ) *
    (minorResolvent (H ω) T z j j - minorResolvent (H ω) (insert i T) z j j)

theorem rankOneError_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (T : Finset (Fin N)) (z : ℂ) (i : Fin N) (ω : Ω) :
    rankOneError H P T z i ω =
      ∑ j : Fin N, (wignerEntryVar H P i j : ℂ) *
        (minorResolvent (H ω) T z j j - minorResolvent (H ω) (insert i T) z j j) := by rfl

/-- Total diagonal self-consistent error `Υ^{(T)}_i = H_{ii} - Z^{(T)}_i + rankOneError`. -/
def diagSchurError {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (T : Finset (Fin N)) (z : ℂ) (i : Fin N) (ω : Ω) : ℂ :=
  H ω i i - diagFluct H P T z i ω + rankOneError H P T z i ω

theorem diagSchurError_def {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω)
    (T : Finset (Fin N)) (z : ℂ) (i : Fin N) (ω : Ω) :
    diagSchurError H P T z i ω =
      H ω i i - diagFluct H P T z i ω + rankOneError H P T z i ω := by rfl

/-- Coarse trace interlacing bound `‖tr G^{(T)} - tr G^{(iT)}‖ ≤ z.im⁻¹`. -/
theorem norm_trace_minorResolvent_sub_le_inv_im {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {i : Fin N} (hi : i ∉ T) :
    ‖(minorResolvent A T z).trace - (minorResolvent A (insert i T) z).trace‖ ≤ z.im⁻¹ := by
  have h1 := norm_trace_minorResolvent_sub_le hA T hz hi
  have hGne : minorResolvent A T z i i ≠ 0 := minorResolvent_self_ne_zero hA T hz.ne' hi
  have hrat : (minorResolvent A T z i i).im / ‖minorResolvent A T z i i‖ ≤ 1 :=
    (div_le_one (norm_pos_iff.mpr hGne)).mpr
      ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  refine h1.trans ?_
  calc (minorResolvent A T z i i).im / ‖minorResolvent A T z i i‖ / z.im
      ≤ 1 / z.im := div_le_div_of_nonneg_right hrat hz.le
    _ = z.im⁻¹ := one_div _

/-- Self-consistent diagonal Schur identity in the form required by
`generalized_wigner_selfConsistent_stability`. -/
theorem inv_minorResolvent_self_eq_selfConsistent {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (T : Finset (Fin N))
    {z : ℂ} (hz : z.im ≠ 0) {i : Fin N} (hi : i ∉ T) (ω : Ω) :
    (minorResolvent (H ω) T z i i)⁻¹ =
      -z - ∑ j : Fin N, (wignerEntryVar H P i j : ℂ) * minorResolvent (H ω) T z j j +
        diagSchurError H P T z i ω := by
  rw [inv_minorResolvent_self_eq (hW.isHermitian ω) T hz hi]
  simp only [diagSchurError, diagFluct, rankOneError, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Column Ward identity `∑ a, ‖G^{(T)}_{ai}‖² = Im G^{(T)}_{ii} / z.im`. -/
theorem sum_norm_minorResolvent_col_sq {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) {i : Fin N} (hi : i ∉ T) :
    ∑ a : Fin N, ‖minorResolvent A T z a i‖ ^ 2 = (minorResolvent A T z i i).im / z.im := by
  have hzc : (conj z).im ≠ 0 := by simpa using hz
  have hrow := sum_norm_minorResolvent_apply_sq hA T hzc hi
  have hconj (a b : Fin N) :
      minorResolvent A T z a b = star (minorResolvent A T (conj z) b a) := by
    have h := congr_fun (congr_fun (conjTranspose_minorResolvent hA T (conj z)) a) b
    rw [Matrix.conjTranspose_apply, conj_conj] at h; exact h.symm
  have hsum : ∑ a : Fin N, ‖minorResolvent A T z a i‖ ^ 2 =
      ∑ a : Fin N, ‖minorResolvent A T (conj z) i a‖ ^ 2 :=
    Finset.sum_congr rfl fun a _ ↦ by rw [hconj a i, norm_star]
  rw [hsum, hrow, hconj i i]
  simp [div_neg, neg_div]

/-- Frobenius Ward identity `∑ a, ∑ b, ‖G^{(U)}_{ab}‖² = Im (tr G^{(U)}) / z.im`. -/
theorem sum_norm_minorResolvent_sq_eq_trace_im_div {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (U : Finset (Fin N)) {z : ℂ} (hz : z.im ≠ 0) :
    ∑ a : Fin N, ∑ b : Fin N, ‖minorResolvent A U z a b‖ ^ 2 =
      (minorResolvent A U z).trace.im / z.im := by
  have hterm (a : Fin N) :
      ∑ b : Fin N, ‖minorResolvent A U z a b‖ ^ 2 = (minorResolvent A U z a a).im / z.im := by
    by_cases ha : a ∉ U
    · exact sum_norm_minorResolvent_apply_sq hA U hz ha
    · push Not at ha
      rw [minorResolvent_apply_of_mem_left A U z ha a, Complex.zero_im, zero_div]
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [minorResolvent_apply_of_mem_left A U z ha b, norm_zero, sq, mul_zero]
  simp_rw [hterm, ← Finset.sum_div, Matrix.trace, Matrix.diag, Complex.im_sum]

/-- Nonnegativity of `Im (tr G^{(U)})` for `0 < z.im`. -/
theorem trace_im_minorResolvent_nonneg {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (U : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) :
    0 ≤ (minorResolvent A U z).trace.im := by
  simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  by_cases ha : a ∉ U
  · exact (im_minorResolvent_self_pos hA U hz ha).le
  · push Not at ha
    rw [minorResolvent_apply_of_mem_left A U z ha a, Complex.zero_im]

/-- Deterministic bound on `rankOneError` via AM-GM and row/column Ward identities. -/
theorem norm_rankOneError_le {Ω : Type*} [MeasurableSpace Ω]
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hN : 1 ≤ N)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {i : Fin N} (hi : i ∉ T) (ω : Ω) :
    ‖rankOneError H P T z i ω‖ ≤
      (c₂ / (N : ℝ)) * ‖minorResolvent (H ω) T z i i‖ + c₂ / ((N : ℝ) * z.im) := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₂ : 0 ≤ c₂ := le_trans hWd.1.le hWd.2.1
  have hGii_ne : minorResolvent (H ω) T z i i ≠ 0 :=
    minorResolvent_self_ne_zero (hW.isHermitian ω) T hz.ne' hi
  have hGii_pos : 0 < ‖minorResolvent (H ω) T z i i‖ := norm_pos_iff.mpr hGii_ne
  rw [rankOneError, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [minorResolvent_apply_of_mem_left (H ω) (insert i T) z (Finset.mem_insert_self i T) i,
      sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (wignerEntryVar_nonneg H P i i)]
    exact mul_le_mul_of_nonneg_right (hWd.2.2.2.2.2.2.2.2.2.2 i i) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans ?_
    have hterm (j : Fin N) (hj : j ∈ Finset.univ.erase i) :
        ‖(wignerEntryVar H P i j : ℂ) *
            (minorResolvent (H ω) T z j j - minorResolvent (H ω) (insert i T) z j j)‖ ≤
          (c₂ / (N : ℝ)) *
            ((‖minorResolvent (H ω) T z j i‖ ^ 2 + ‖minorResolvent (H ω) T z i j‖ ^ 2) /
              (2 * ‖minorResolvent (H ω) T z i i‖)) := by
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wignerEntryVar_nonneg H P i j)]
      by_cases hjT : j ∉ T
      · have hup := minorResolvent_rank_one_update (hW.isHermitian ω) T hz.ne' hjT hjT hi hji hji
        have hdiff : minorResolvent (H ω) T z j j - minorResolvent (H ω) (insert i T) z j j =
            minorResolvent (H ω) T z j i * minorResolvent (H ω) T z i j /
              minorResolvent (H ω) T z i i := by linear_combination hup
        rw [hdiff, norm_div, norm_mul]
        have hamgm :
            ‖minorResolvent (H ω) T z j i‖ * ‖minorResolvent (H ω) T z i j‖ /
                ‖minorResolvent (H ω) T z i i‖ ≤
              (‖minorResolvent (H ω) T z j i‖ ^ 2 + ‖minorResolvent (H ω) T z i j‖ ^ 2) /
                (2 * ‖minorResolvent (H ω) T z i i‖) := by
          rw [div_le_div_iff₀ hGii_pos (by positivity)]
          have hsq := sq_nonneg
            (‖minorResolvent (H ω) T z j i‖ - ‖minorResolvent (H ω) T z i j‖)
          nlinarith
        exact mul_le_mul (hWd.2.2.2.2.2.2.2.2.2.2 i j) hamgm (by positivity) (by positivity)
      · push Not at hjT
        rw [minorResolvent_apply_of_mem_left (H ω) T z hjT j,
          minorResolvent_apply_of_mem_left (H ω) (insert i T) z (Finset.mem_insert_of_mem hjT) j,
          sub_self, norm_zero, mul_zero]
        positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hsum_le :
        ∑ j ∈ Finset.univ.erase i,
            (‖minorResolvent (H ω) T z j i‖ ^ 2 + ‖minorResolvent (H ω) T z i j‖ ^ 2) /
              (2 * ‖minorResolvent (H ω) T z i i‖) ≤
          ∑ j : Fin N,
            (‖minorResolvent (H ω) T z j i‖ ^ 2 + ‖minorResolvent (H ω) T z i j‖ ^ 2) /
              (2 * ‖minorResolvent (H ω) T z i i‖) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
    have hsum_eq :
        ∑ j : Fin N,
            (‖minorResolvent (H ω) T z j i‖ ^ 2 + ‖minorResolvent (H ω) T z i j‖ ^ 2) /
              (2 * ‖minorResolvent (H ω) T z i i‖) =
          ((minorResolvent (H ω) T z i i).im / ‖minorResolvent (H ω) T z i i‖) / z.im := by
      rw [← Finset.sum_div, Finset.sum_add_distrib,
        sum_norm_minorResolvent_col_sq (hW.isHermitian ω) T hz.ne' hi,
        sum_norm_minorResolvent_apply_sq (hW.isHermitian ω) T hz.ne' hi]
      field_simp [hz.ne', hGii_pos.ne']; ring
    have him_le :
        (minorResolvent (H ω) T z i i).im / ‖minorResolvent (H ω) T z i i‖ ≤ 1 := by
      rw [div_le_one hGii_pos]
      exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
    calc (c₂ / (N : ℝ)) * _
        ≤ (c₂ / (N : ℝ)) * (((minorResolvent (H ω) T z i i).im /
            ‖minorResolvent (H ω) T z i i‖) / z.im) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans_eq hsum_eq) (by positivity)
      _ ≤ (c₂ / (N : ℝ)) * (1 / z.im) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right him_le hz.le) (by positivity)
      _ = c₂ / ((N : ℝ) * z.im) := by field_simp [hN_pos.ne', hz.ne']

/-- Lipschitz bound `‖m_sc(z) - m_sc(w)‖ ≤ ‖z - w‖ / z.im` on the upper half-plane. -/
theorem norm_resolventTransform_semicircleReal_sub_le {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖resolventTransform (semicircleReal 0 1) z - resolventTransform (semicircleReal 0 1) w‖ ≤
      ‖z - w‖ / z.im := by
  set mz := resolventTransform (semicircleReal 0 1) z
  set mw := resolventTransform (semicircleReal 0 1) w
  have hmz : mz * mz + z * mz + 1 = 0 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    simpa [semicircleResidual_def] using h
  have hmw : mw * mw + w * mw + 1 = 0 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hw
    simpa [semicircleResidual_def] using h
  have hfac : (mz - mw) * (mz + mw + z) = (w - z) * mw := by linear_combination hmz - hmw
  have him_z : 0 < mz.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have him_w : 0 < mw.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hw
  have hdenom : z.im ≤ ‖mz + mw + z‖ := by
    have h1 : z.im ≤ (mz + mw + z).im := by simp only [Complex.add_im]; linarith
    exact h1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hmw_le : ‖mw‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hw
  rw [le_div_iff₀ hz]
  calc ‖mz - mw‖ * z.im
      ≤ ‖mz - mw‖ * ‖mz + mw + z‖ := mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)
    _ = ‖(mz - mw) * (mz + mw + z)‖ := (norm_mul _ _).symm
    _ = ‖(w - z) * mw‖ := by rw [hfac]
    _ = ‖z - w‖ * ‖mw‖ := by rw [norm_mul, norm_sub_rev]
    _ ≤ ‖z - w‖ * 1 := mul_le_mul_of_nonneg_left hmw_le (norm_nonneg _)
    _ = ‖z - w‖ := mul_one _

end DeterministicSchur

/-! ### Self-normalized high-moment LDI tail bounds for Wigner resolvent fluctuations -/

section WignerLDI

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
  {P : Measure Ω} [IsProbabilityMeasure P] {c₁ c₂ c₃ : ℝ}

private lemma measureReal_gt_le_of_pow {f : Ω → ℂ} {p : ℕ}
    (hint : Integrable (fun ω ↦ ‖f ω‖ ^ (2 * p)) P)
    {t M : ℝ} (ht : 0 < t) (hM : ∫ ω, ‖f ω‖ ^ (2 * p) ∂P ≤ M) :
    P.real {ω | t < ‖f ω‖} ≤ M / t ^ (2 * p) := by
  have htp : 0 < t ^ (2 * p) := pow_pos ht _
  have hsub : {ω | t < ‖f ω‖} ⊆ {ω | t ^ (2 * p) ≤ ‖f ω‖ ^ (2 * p)} :=
    fun ω hω ↦ pow_le_pow_left₀ ht.le (le_of_lt hω) _
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ pow_nonneg (norm_nonneg (f ω)) (2 * p)) hint (t ^ (2 * p))
  have hmeas_ge : P.real {ω | t ^ (2 * p) ≤ ‖f ω‖ ^ (2 * p)} ≤ M / t ^ (2 * p) := by
    rw [le_div_iff₀' htp]; exact hmarkov.trans hM
  exact (measureReal_mono hsub).trans hmeas_ge

/-- Single-entry high-moment tail bound `P(t / √N < ‖H_{ij}‖) ≤ (K / t)^{2p}`. -/
theorem measureReal_norm_entry_gt_le (hN : 1 ≤ N)
    (p : ℕ) (hp : 1 ≤ p) {K t : ℝ} (ht : 0 < t)
    {i j : Fin N}
    (hLp : MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) ((2 * p : ℕ) : ℝ≥0∞) P)
    (hmom : ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (2 * p) ∂P ≤ K ^ (2 * p)) :
    P.real {ω | t / Real.sqrt N < ‖H ω i j‖} ≤ (K / t) ^ (2 * p) := by
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hint : Integrable (fun ω ↦ ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ (2 * p)) P :=
    hLp.integrable_norm_pow (by positivity)
  have hset : {ω | t / Real.sqrt N < ‖H ω i j‖} =
      {ω | t < ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖} := by
    ext ω
    simp only [mem_ofPred_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
      div_lt_iff₀ hsqrt_pos, mul_comm]
  rw [hset]
  exact (measureReal_gt_le_of_pow hint ht hmom).trans_eq (div_pow K t _).symm

/-- High-moment tail bound for the average of diagonal entries `N⁻¹ ∑_i H_{ii}`. -/
theorem measureReal_norm_avg_diag_gt_le (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) (p : ℕ) (hp : 1 ≤ p) {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t)
    (hLp : ∀ i : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i i) ((2 * p : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ i : Fin N, ∀ m, 2 ≤ m → m ≤ 2 * p →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i i‖ ^ m ∂P ≤ K ^ m) :
    P.real {ω | t / (N : ℝ) < ‖(N : ℂ)⁻¹ * ∑ i : Fin N, H ω i i‖} ≤
      ((2 * p : ℝ) * K / t) ^ (2 * p) := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  let X : Fin N → Ω → ℂ := fun i ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i i
  let a : Fin N → ℂ := fun _ ↦ (((N : ℝ) * Real.sqrt N)⁻¹ : ℝ)
  have hindep : iIndepFun X P :=
    (iIndepFun_diag_of_wigner hW).comp (fun _ x ↦ ((Real.sqrt N : ℝ) : ℂ) * x)
      (fun _ ↦ measurable_const.mul measurable_id)
  have hmeasX : ∀ i, Measurable (X i) := fun i ↦
    measurable_const.mul (hWd.2.2.2.2.1 i i)
  have hmean : ∀ i, ∫ ω, X i ω ∂P = 0 := fun i ↦ by
    dsimp [X]; rw [integral_const_mul, hWd.2.2.2.2.2.2.2.1 i i, mul_zero]
  have hbd := integral_norm_sum_mul_pow_two_mul_le hindep hmeasX hmean p hLp hK hmom a
  have hsum_eq (ω : Ω) :
      ∑ i : Fin N, a i * X i ω = (N : ℂ)⁻¹ * ∑ i : Fin N, H ω i i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [a, X]
    have h1 : ((((N : ℝ) * Real.sqrt N)⁻¹ : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) =
        (N : ℂ)⁻¹ := by
      have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hs_ne : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
      push_cast; field_simp [hN_ne, hs_ne]
    rw [← mul_assoc, h1]
  have hnorm_a : ∑ i : Fin N, ‖a i‖ ^ 2 = (N : ℝ)⁻¹ ^ 2 := by
    simp only [a, Complex.norm_real, Real.norm_of_nonneg (by positivity :
      0 ≤ ((N : ℝ) * Real.sqrt N)⁻¹), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_pow, mul_pow, Real.sq_sqrt hN_pos.le]
    field_simp [hN_pos.ne']
  have hsum_int : Integrable (fun ω ↦ ‖∑ i : Fin N, a i * X i ω‖ ^ (2 * p)) P :=
    (memLp_finsetSum _ fun i _ ↦ (hLp i).const_mul (a i)).integrable_norm_pow (by positivity)
  have hmark := measureReal_gt_le_of_pow hsum_int (div_pos ht hN_pos) hbd
  have hset : {ω | t / (N : ℝ) < ‖(N : ℂ)⁻¹ * ∑ i : Fin N, H ω i i‖} =
      {ω | t / (N : ℝ) < ‖∑ i : Fin N, a i * X i ω‖} := by
    ext ω; simp [hsum_eq ω]
  rw [hset]
  refine hmark.trans_eq ?_
  rw [hnorm_a, ← pow_mul, show 2 * p = 2 * p from rfl, div_pow, div_pow, inv_pow]
  field_simp [ht.ne', hN_pos.ne']

/-- Self-normalized high-moment tail bound for the diagonal Schur fluctuation `diagFluct`. -/
theorem measureReal_norm_diagFluct_gt_le (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) (i : Fin N)
    (p : ℕ) (hp : 1 ≤ p) {K t : ℝ} (hK : 1 ≤ K) (ht : 0 < t)
    (hLp : ∀ a : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a i) ((4 * p : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ a : Fin N, ∀ m, 2 ≤ m → m ≤ 4 * p →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a i‖ ^ m ∂P ≤ K ^ m) :
    P.real {ω | t * Real.sqrt ((minorResolvent (H ω) (insert i T) z).trace.im /
        ((N : ℝ) ^ 2 * z.im)) < ‖diagFluct H P T z i ω‖} ≤
      ((16 * (p : ℝ) * (K ^ 2 + c₂)) / t) ^ (2 * p) +
        (2 * ((4 * p : ℝ) * K) ^ 2 / t) ^ (2 * p) := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hc₂ : 0 ≤ c₂ := le_trans hWd.1.le hWd.2.1
  let U := insert i T
  let ι := {x : Fin N // x ∉ U}
  let X : ι → Ω → ℂ := fun a ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a.val i
  let Y : ι → Ω → ℂ := fun a ω ↦
    ((‖X a ω‖ ^ 2 - (N : ℝ) * wignerEntryVar H P i a.val : ℝ) : ℂ)
  let aVec : Ω → ι → ℂ := fun ω a ↦ (N : ℂ)⁻¹ * minorResolvent (H ω) U z a.val a.val
  let Bmat : Ω → Matrix ι ι ℂ :=
    fun ω a b ↦ (N : ℂ)⁻¹ * minorResolvent (H ω) U z a.val b.val
  have hindX : iIndepFun X P :=
    (iIndepFun_col_of_wigner hW T i).comp (fun _ x ↦ ((Real.sqrt N : ℝ) : ℂ) * x)
      (fun _ ↦ measurable_const.mul measurable_id)
  have hmeasX : ∀ a : ι, Measurable (X a) := fun a ↦
    measurable_const.mul (hWd.2.2.2.2.1 a.val i)
  have hmeanX : ∀ a : ι, ∫ ω, X a ω ∂P = 0 := fun a ↦ by
    dsimp [X]; rw [integral_const_mul, hWd.2.2.2.2.2.2.2.1 a.val i, mul_zero]
  have hindY : iIndepFun Y P := by
    refine hindX.comp
      (fun a x ↦ ((‖x‖ ^ 2 - (N : ℝ) * wignerEntryVar H P i a.val : ℝ) : ℂ))
      fun a ↦ Complex.continuous_ofReal.measurable.comp
        ((continuous_norm.pow 2).measurable.sub measurable_const)
  have hmeasY : ∀ a : ι, Measurable (Y a) := fun a ↦
    Complex.continuous_ofReal.measurable.comp
      (((hmeasX a).norm.pow_const 2).sub measurable_const)
  have hmeanY : ∀ a : ι, ∫ ω, Y a ω ∂P = 0 := fun a ↦ by
    dsimp [Y]
    rw [integral_complex_ofReal]
    have hsq (ω : Ω) : ‖X a ω‖ ^ 2 = (N : ℝ) * ‖H ω a.val i‖ ^ 2 := by
      simp only [X, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, mul_pow,
        Real.sq_sqrt hN_pos.le]
    have hint1 : Integrable (fun ω ↦ ‖X a ω‖ ^ 2) P :=
      ((hLp a.val).mono_exponent (by norm_cast; omega)).integrable_norm_pow (by positivity)
    rw [integral_sub hint1 (integrable_const _), integral_const]
    simp only [smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    simp_rw [hsq, integral_const_mul]
    have hvar : ∫ ω, ‖H ω a.val i‖ ^ 2 ∂P = wignerEntryVar H P i a.val :=
      wignerEntryVar_symm hW a.val i
    rw [hvar, sub_self, Complex.ofReal_zero]
  have hcolInd := indepFun_col_minorResolvent_of_wigner hW T i z
  have hmeasG := measurable_minorResolvent_of_wigner hW U z
  have hmeasA : Measurable aVec :=
    Measurable.of_eval fun a ↦
      measurable_const.mul
        ((measurable_pi_apply a.val).comp ((measurable_pi_apply a.val).comp hmeasG))
  have hmeasB : Measurable Bmat :=
    Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
      measurable_const.mul
        ((measurable_pi_apply b.val).comp ((measurable_pi_apply a.val).comp hmeasG))
  have hXA : IndepFun (fun ω a ↦ Y a ω) aVec P := by
    let φY : (ι → ℂ) → (ι → ℂ) := fun v a ↦
      ((‖((Real.sqrt N : ℝ) : ℂ) * v a‖ ^ 2 -
        (N : ℝ) * wignerEntryVar H P i a.val : ℝ) : ℂ)
    let φA : (Fin N → Fin N → ℂ) → (ι → ℂ) := fun M a ↦ (N : ℂ)⁻¹ * M a.val a.val
    have hφY : Measurable φY := Measurable.of_eval fun a ↦
      Complex.continuous_ofReal.measurable.comp
        (((measurable_const.mul (measurable_pi_apply a)).norm.pow_const 2).sub measurable_const)
    have hφA : Measurable φA := Measurable.of_eval fun a ↦
      measurable_const.mul ((measurable_pi_apply a.val).comp (measurable_pi_apply a.val))
    exact hcolInd.comp hφY hφA
  have hXB : IndepFun (fun ω a ↦ X a ω) Bmat P := by
    let φX : (ι → ℂ) → (ι → ℂ) := fun v a ↦ ((Real.sqrt N : ℝ) : ℂ) * v a
    let φB : (Fin N → Fin N → ℂ) → Matrix ι ι ℂ :=
      fun M a b ↦ (N : ℂ)⁻¹ * M a.val b.val
    have hφX : Measurable φX :=
      Measurable.of_eval fun a ↦ measurable_const.mul (measurable_pi_apply a)
    have hφB : Measurable φB := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
      measurable_const.mul ((measurable_pi_apply b.val).comp (measurable_pi_apply a.val))
    exact hcolInd.comp hφX hφB
  have hY_le (a : ι) (ω : Ω) : ‖Y a ω‖ ≤ ‖X a ω‖ ^ 2 + c₂ := by
    simp only [Y, Complex.norm_real, Real.norm_eq_abs]
    have hv_nn : 0 ≤ (N : ℝ) * wignerEntryVar H P i a.val :=
      mul_nonneg hN_pos.le (wignerEntryVar_nonneg H P i a.val)
    have hv_le : (N : ℝ) * wignerEntryVar H P i a.val ≤ c₂ := by
      have h := mul_le_mul_of_nonneg_left (hWd.2.2.2.2.2.2.2.2.2.2 i a.val) hN_pos.le
      rwa [mul_div_cancel₀ _ hN_pos.ne'] at h
    rw [abs_le]; constructor <;> linarith [sq_nonneg ‖X a ω‖]
  have hLpY (a : ι) : MemLp (Y a) ((2 * p : ℕ) : ℝ≥0∞) P := by
    have hX2 : MemLp (fun ω ↦ ‖X a ω‖ ^ 2) ((2 * p : ℕ) : ℝ≥0∞) P := by
      have hdiv := (hLp a.val).norm_rpow_div (q := 2) (Or.inr (by norm_num)) ENNReal.ofNat_ne_top
      have hexp : ((4 * p : ℕ) : ℝ≥0∞) / 2 = ((2 * p : ℕ) : ℝ≥0∞) := by
        rw [show (4 * p : ℕ) = (2 * p) * 2 by ring, Nat.cast_mul, Nat.cast_ofNat,
          div_eq_mul_inv, mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one]
      rw [hexp] at hdiv
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hdiv
    refine (hX2.add (memLp_const c₂)).mono' (hmeasY a).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ ‖X a ω‖ ^ 2 + c₂ := by positivity
    simpa [Real.norm_of_nonneg hnn] using hY_le a ω
  have hmomY (a : ι) (m : ℕ) (hm2 : 2 ≤ m) (hm2p : m ≤ 2 * p) :
      ∫ ω, ‖Y a ω‖ ^ m ∂P ≤ (4 * (K ^ 2 + c₂)) ^ m := by
    have hpt (ω : Ω) :
        ‖Y a ω‖ ^ m ≤ (2 : ℝ) ^ m * (‖X a ω‖ ^ (2 * m) + c₂ ^ m) := by
      have h1 : ‖Y a ω‖ ^ m ≤ (‖X a ω‖ ^ 2 + c₂) ^ m :=
        pow_le_pow_left₀ (norm_nonneg _) (hY_le a ω) m
      have h2 : ‖X a ω‖ ^ 2 + c₂ ≤ 2 * max (‖X a ω‖ ^ 2) c₂ := by
        linarith [le_max_left (‖X a ω‖ ^ 2) c₂, le_max_right (‖X a ω‖ ^ 2) c₂]
      have h3 :
          (‖X a ω‖ ^ 2 + c₂) ^ m ≤ (2 : ℝ) ^ m * (max (‖X a ω‖ ^ 2) c₂) ^ m := by
        calc (‖X a ω‖ ^ 2 + c₂) ^ m ≤ (2 * max (‖X a ω‖ ^ 2) c₂) ^ m :=
              pow_le_pow_left₀ (by positivity) h2 m
          _ = (2 : ℝ) ^ m * (max (‖X a ω‖ ^ 2) c₂) ^ m := mul_pow _ _ _
      have h4 : (max (‖X a ω‖ ^ 2) c₂) ^ m ≤ ‖X a ω‖ ^ (2 * m) + c₂ ^ m := by
        rcases le_total (‖X a ω‖ ^ 2) c₂ with hle | hle
        · rw [max_eq_right hle]; exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
        · rw [max_eq_left hle, ← pow_mul]; exact le_add_of_nonneg_right (pow_nonneg hc₂ m)
      exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity)))
    have hintX : Integrable (fun ω ↦ ‖X a ω‖ ^ (2 * m)) P :=
      ((hLp a.val).mono_exponent (by norm_cast; omega)).integrable_norm_pow (by positivity)
    have hintY : Integrable (fun ω ↦ ‖Y a ω‖ ^ m) P :=
      ((hLpY a).mono_exponent (by exact_mod_cast hm2p)).integrable_norm_pow (by positivity)
    calc ∫ ω, ‖Y a ω‖ ^ m ∂P
        ≤ ∫ ω, (2 : ℝ) ^ m * (‖X a ω‖ ^ (2 * m) + c₂ ^ m) ∂P :=
          integral_mono hintY ((hintX.add (integrable_const _)).const_mul _) hpt
      _ = (2 : ℝ) ^ m * (∫ ω, ‖X a ω‖ ^ (2 * m) ∂P + c₂ ^ m) := by
          rw [integral_const_mul, integral_add hintX (integrable_const _), integral_const]
          simp
      _ ≤ (2 : ℝ) ^ m * (K ^ (2 * m) + c₂ ^ m) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (hmom a.val (2 * m) (by omega) (by omega)) le_rfl) (by positivity)
      _ ≤ (2 : ℝ) ^ m * ((K ^ 2 + c₂) ^ m + (K ^ 2 + c₂) ^ m) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith) m
          · exact pow_le_pow_left₀ hc₂ (by nlinarith) m
      _ = (2 : ℝ) ^ (m + 1) * (K ^ 2 + c₂) ^ m := by rw [pow_succ]; ring
      _ ≤ (4 : ℝ) ^ m * (K ^ 2 + c₂) ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (2 : ℝ) ^ (m + 1) ≤ (2 : ℝ) ^ (2 * m) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          rwa [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
      _ = (4 * (K ^ 2 + c₂)) ^ m := (mul_pow _ _ _).symm
  have hdiag_bd := measureReal_norm_sum_mul_gt_le_of_indepFun hindY hmeasY hmeanY hmeasA hXA
    p hp hLpY (by positivity : 0 ≤ 4 * (K ^ 2 + c₂)) (half_pos ht) hmomY
  have hoff_bd := measureReal_norm_offDiagQuadForm_gt_le_of_indepFun hindX hmeasX hmeanX
    hmeasB hXB p hp (fun a ↦ hLp a.val) (by linarith) (half_pos ht) (fun a ↦ hmom a.val)
  have hdecomp (ω : Ω) :
      diagFluct H P T z i ω =
        (∑ a : ι, aVec ω a * Y a ω) + offDiagQuadForm (Bmat ω) X ω := by
    have hsplit_main :
        (∑ a : Fin N, ∑ b : Fin N, H ω i a * minorResolvent (H ω) U z a b * H ω b i) =
          (∑ a : ι, H ω i a.val * minorResolvent (H ω) U z a.val a.val * H ω a.val i) +
            offDiagQuadForm (Bmat ω) X ω := by
      have h1 :
          (∑ a : Fin N, ∑ b : Fin N, H ω i a * minorResolvent (H ω) U z a b * H ω b i) =
            ∑ a : ι, ∑ b : ι,
              H ω i a.val * minorResolvent (H ω) U z a.val b.val * H ω b.val i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N ↦ a ∉ U)]
        have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a ∉ U),
            ∑ b : Fin N, H ω i a * minorResolvent (H ω) U z a b * H ω b i = 0 :=
          Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
            rw [minorResolvent_apply_of_mem_left (H ω) U z
              (not_not.mp (Finset.mem_filter.mp ha).2) b]; ring
        rw [h0, add_zero]
        refine (Finset.sum_bij (fun (a : ι) _ ↦ a.val)
          (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
          (fun a _ ↦ ?_)).symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin N ↦ b ∉ U)]
        have h0b : ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ ¬ b ∉ U),
            H ω i a.val * minorResolvent (H ω) U z a.val b * H ω b i = 0 :=
          Finset.sum_eq_zero fun b hb ↦ by
            rw [minorResolvent_apply_of_mem_right (H ω) U z a.val
              (not_not.mp (Finset.mem_filter.mp hb).2)]; ring
        rw [h0b, add_zero]
        exact Finset.sum_bij (fun (b : ι) _ ↦ b.val)
          (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [h1, offDiagQuadForm_def]
      have hsplit_inner (a : ι) :
          ∑ b : ι, H ω i a.val * minorResolvent (H ω) U z a.val b.val * H ω b.val i =
            H ω i a.val * minorResolvent (H ω) U z a.val a.val * H ω a.val i +
              ∑ b ∈ Finset.univ.erase a,
                star (X a ω) * Bmat ω a b * X b ω := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
        congr 1
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp [X, Bmat]
        have hconj : starRingEnd ℂ (((Real.sqrt N : ℝ) : ℂ) * H ω a.val i) =
            ((Real.sqrt N : ℝ) : ℂ) * H ω i a.val := by
          rw [map_mul, Complex.conj_ofReal]
          congr 1
          exact (hW.isHermitian ω).apply i a.val
        rw [hconj]
        have hcancel :
            ((Real.sqrt N : ℝ) : ℂ) * (N : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ) = 1 := by
          have : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = (N : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN_pos.le, Complex.ofReal_natCast]
          calc ((Real.sqrt N : ℝ) : ℂ) * (N : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)
              = (((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ)) * (N : ℂ)⁻¹ := by
                ring
            _ = (N : ℂ) * (N : ℂ)⁻¹ := by rw [this]
            _ = 1 := mul_inv_cancel₀ hN_ne
        calc H ω i a.val * minorResolvent (H ω) U z a.val b.val * H ω b.val i
            = 1 * (H ω i a.val * minorResolvent (H ω) U z a.val b.val * H ω b.val i) :=
                (one_mul _).symm
          _ = (((Real.sqrt N : ℝ) : ℂ) * (N : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)) *
                (H ω i a.val * minorResolvent (H ω) U z a.val b.val * H ω b.val i) := by
                    rw [hcancel]
          _ = ((Real.sqrt N : ℝ) : ℂ) * H ω i a.val *
                ((N : ℂ)⁻¹ * minorResolvent (H ω) U z a.val b.val) *
                (((Real.sqrt N : ℝ) : ℂ) * H ω b.val i) := by ring
      simp_rw [hsplit_inner, Finset.sum_add_distrib]
    have hvar_sum :
        ∑ a : Fin N, (wignerEntryVar H P i a : ℂ) * minorResolvent (H ω) U z a a =
          ∑ a : ι, (wignerEntryVar H P i a.val : ℂ) * minorResolvent (H ω) U z a.val a.val := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N ↦ a ∉ U)]
      have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a ∉ U),
          (wignerEntryVar H P i a : ℂ) * minorResolvent (H ω) U z a a = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by
          rw [minorResolvent_apply_of_mem_left (H ω) U z
            (not_not.mp (Finset.mem_filter.mp ha).2) a, mul_zero]
      rw [h0, add_zero]
      exact (Finset.sum_bij (fun (a : ι) _ ↦ a.val)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)).symm
    rw [diagFluct, hsplit_main, hvar_sum]
    have hdiag_eq :
        (∑ a : ι, H ω i a.val * minorResolvent (H ω) U z a.val a.val * H ω a.val i) -
          ∑ a : ι, (wignerEntryVar H P i a.val : ℂ) * minorResolvent (H ω) U z a.val a.val =
          ∑ a : ι, aVec ω a * Y a ω := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      dsimp [aVec, Y, X]
      have hhh : H ω i a.val * H ω a.val i = ((‖H ω a.val i‖ ^ 2 : ℝ) : ℂ) := by
        rw [show H ω i a.val = starRingEnd ℂ (H ω a.val i) from
          ((hW.isHermitian ω).apply i a.val).symm, Complex.conj_mul']
        push_cast; rfl
      have hsq : ((‖((Real.sqrt N : ℝ) : ℂ) * H ω a.val i‖ ^ 2 : ℝ) : ℂ) =
          (N : ℂ) * ((‖H ω a.val i‖ ^ 2 : ℝ) : ℂ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, mul_pow,
          Real.sq_sqrt hN_pos.le]
        push_cast; rfl
      rw [Complex.ofReal_sub, hsq, Complex.ofReal_mul, Complex.ofReal_natCast]
      calc H ω i a.val * minorResolvent (H ω) U z a.val a.val * H ω a.val i -
              (wignerEntryVar H P i a.val : ℂ) * minorResolvent (H ω) U z a.val a.val
          = (H ω i a.val * H ω a.val i - (wignerEntryVar H P i a.val : ℂ)) *
              minorResolvent (H ω) U z a.val a.val := by ring
        _ = (((‖H ω a.val i‖ ^ 2 : ℝ) : ℂ) - (wignerEntryVar H P i a.val : ℂ)) *
              minorResolvent (H ω) U z a.val a.val := by rw [hhh]
        _ = (N : ℂ)⁻¹ * minorResolvent (H ω) U z a.val a.val *
              ((N : ℂ) * ((‖H ω a.val i‖ ^ 2 : ℝ) : ℂ) -
                (N : ℂ) * (wignerEntryVar H P i a.val : ℂ)) := by
            field_simp [hN_ne]
    linear_combination hdiag_eq
  have hnorm_le (ω : Ω) :
      Real.sqrt (∑ a : ι, ‖aVec ω a‖ ^ 2) ≤
        Real.sqrt ((minorResolvent (H ω) U z).trace.im / ((N : ℝ) ^ 2 * z.im)) ∧
      Real.sqrt (∑ a : ι, ∑ b ∈ Finset.univ.erase a, ‖Bmat ω a b‖ ^ 2) ≤
        Real.sqrt ((minorResolvent (H ω) U z).trace.im / ((N : ℝ) ^ 2 * z.im)) := by
    have hfull :
        ∑ a : ι, ∑ b : ι, ‖Bmat ω a b‖ ^ 2 =
          (minorResolvent (H ω) U z).trace.im / ((N : ℝ) ^ 2 * z.im) := by
      have hB : ∑ a : ι, ∑ b : ι, ‖Bmat ω a b‖ ^ 2 =
          ((N : ℝ) ^ 2)⁻¹ *
            ∑ a : Fin N, ∑ b : Fin N, ‖minorResolvent (H ω) U z a b‖ ^ 2 := by
        have hsum_full :
            ∑ a : Fin N, ∑ b : Fin N, ‖minorResolvent (H ω) U z a b‖ ^ 2 =
              ∑ a : ι, ∑ b : ι, ‖minorResolvent (H ω) U z a.val b.val‖ ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N ↦ a ∉ U)]
          have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a ∉ U),
              ∑ b : Fin N, ‖minorResolvent (H ω) U z a b‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
              rw [minorResolvent_apply_of_mem_left (H ω) U z
                (not_not.mp (Finset.mem_filter.mp ha).2) b, norm_zero, sq, mul_zero]
          rw [h0, add_zero]
          refine (Finset.sum_bij (fun (a : ι) _ ↦ a.val)
            (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
            (fun a _ ↦ ?_)).symm
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin N ↦ b ∉ U)]
          have h0b : ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ ¬ b ∉ U),
              ‖minorResolvent (H ω) U z a.val b‖ ^ 2 = 0 :=
            Finset.sum_eq_zero fun b hb ↦ by
              rw [minorResolvent_apply_of_mem_right (H ω) U z a.val
                (not_not.mp (Finset.mem_filter.mp hb).2), norm_zero, sq, mul_zero]
          rw [h0b, add_zero]
          exact Finset.sum_bij (fun (b : ι) _ ↦ b.val)
            (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
        rw [hsum_full, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [Bmat, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      rw [hB, sum_norm_minorResolvent_sq_eq_trace_im_div (hW.isHermitian ω) U hz.ne']
      ring
    refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
    · rw [← hfull]
      exact Finset.sum_le_sum fun a _ ↦
        Finset.single_le_sum (f := fun b : ι ↦ ‖Bmat ω a b‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    · rw [← hfull]
      exact Finset.sum_le_sum fun a _ ↦
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hsub :
      {ω | t * Real.sqrt ((minorResolvent (H ω) U z).trace.im / ((N : ℝ) ^ 2 * z.im)) <
          ‖diagFluct H P T z i ω‖} ⊆
        {ω | (t / 2) * Real.sqrt (∑ a : ι, ‖aVec ω a‖ ^ 2) <
          ‖∑ a : ι, aVec ω a * Y a ω‖} ∪
        {ω | (t / 2) *
            Real.sqrt (∑ a : ι, ∑ b ∈ Finset.univ.erase a, ‖Bmat ω a b‖ ^ 2) <
          ‖offDiagQuadForm (Bmat ω) X ω‖} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hcon
    push Not at hcon
    have htri := norm_add_le (∑ a : ι, aVec ω a * Y a ω) (offDiagQuadForm (Bmat ω) X ω)
    rw [← hdecomp ω] at htri
    have h1 := hcon.1.trans (mul_le_mul_of_nonneg_left (hnorm_le ω).1 (half_pos ht).le)
    have h2 := hcon.2.trans (mul_le_mul_of_nonneg_left (hnorm_le ω).2 (half_pos ht).le)
    linarith
  refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (add_le_add (hdiag_bd.trans_eq ?_) (hoff_bd.trans_eq ?_))
  · congr 1; field_simp [ht.ne']; ring
  · congr 1; field_simp [ht.ne']

/-- Self-normalized high-moment tail bound for the off-diagonal bilinear form `offDiagBilinear`. -/
theorem measureReal_norm_offDiagBilinear_gt_le (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃)
    (hN : 1 ≤ N) (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) {i j : Fin N} (hij : i ≠ j)
    (p : ℕ) (hp : 1 ≤ p) {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t)
    (hLpI : ∀ a : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a i) ((4 * p : ℕ) : ℝ≥0∞) P)
    (hLpJ : ∀ b : Fin N,
      MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω b j) ((4 * p : ℕ) : ℝ≥0∞) P)
    (hmomI : ∀ a : Fin N, ∀ m, 2 ≤ m → m ≤ 4 * p →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω a i‖ ^ m ∂P ≤ K ^ m)
    (hmomJ : ∀ b : Fin N, ∀ m, 2 ≤ m → m ≤ 4 * p →
      ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω b j‖ ^ m ∂P ≤ K ^ m) :
    P.real {ω | t * Real.sqrt ((minorResolvent (H ω) (insert j (insert i T)) z).trace.im /
        ((N : ℝ) ^ 2 * z.im)) < ‖offDiagBilinear H T z i j ω‖} ≤
      (((4 * p : ℝ) * K) ^ 2 / t) ^ (2 * p) := by
  have hWd := (isAsymptoticWignerMatrix_def _ _ _ _ _).mp hW
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  let U := insert j (insert i T)
  let ι := {x : Fin N // x ∉ U}
  let X : ι → Ω → ℂ := fun a ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω a.val i
  let Y : ι → Ω → ℂ := fun b ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω b.val j
  let B : Ω → ι → ι → ℂ :=
    fun ω a b ↦ (N : ℂ)⁻¹ * minorResolvent (H ω) U z a.val b.val
  have hindXY : iIndepFun (Sum.elim X Y) P := by
    refine ((iIndepFun_two_cols_of_wigner hW T hij).comp
      (fun _ x ↦ ((Real.sqrt N : ℝ) : ℂ) * x)
      (fun _ ↦ measurable_const.mul measurable_id)).congr
      fun s ↦ Eventually.of_forall fun ω ↦ ?_
    cases s <;> rfl
  have hmeasX : ∀ a : ι, Measurable (X a) := fun a ↦
    measurable_const.mul (hWd.2.2.2.2.1 a.val i)
  have hmeasY : ∀ b : ι, Measurable (Y b) := fun b ↦
    measurable_const.mul (hWd.2.2.2.2.1 b.val j)
  have hmeanX : ∀ a : ι, ∫ ω, X a ω ∂P = 0 := fun a ↦ by
    dsimp [X]; rw [integral_const_mul, hWd.2.2.2.2.2.2.2.1 a.val i, mul_zero]
  have hmeanY : ∀ b : ι, ∫ ω, Y b ω ∂P = 0 := fun b ↦ by
    dsimp [Y]; rw [integral_const_mul, hWd.2.2.2.2.2.2.2.1 b.val j, mul_zero]
  have hmeasG := measurable_minorResolvent_of_wigner hW U z
  have hmeasB : Measurable B :=
    Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
      measurable_const.mul
        ((measurable_pi_apply b.val).comp ((measurable_pi_apply a.val).comp hmeasG))
  have hXYB : IndepFun (fun ω s ↦ Sum.elim X Y s ω) B P := by
    let φL : (ι ⊕ ι → ℂ) → (ι ⊕ ι → ℂ) :=
      fun v s ↦ ((Real.sqrt N : ℝ) : ℂ) * v s
    let φR : (Fin N → Fin N → ℂ) → (ι → ι → ℂ) :=
      fun M a b ↦ (N : ℂ)⁻¹ * M a.val b.val
    have hφL : Measurable φL :=
      Measurable.of_eval fun s ↦ measurable_const.mul (measurable_pi_apply s)
    have hφR : Measurable φR := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦
      measurable_const.mul ((measurable_pi_apply b.val).comp (measurable_pi_apply a.val))
    have hcomp := (indepFun_two_cols_minorResolvent_of_wigner hW T z).comp hφL hφR
    have heqL : (φL ∘ fun ω (s : ι ⊕ ι) ↦
        Sum.elim (fun a ω' ↦ H ω' a.val i) (fun b ω' ↦ H ω' b.val j) s ω) =
        fun ω s ↦ Sum.elim X Y s ω := by
      ext ω s; cases s <;> rfl
    rwa [heqL] at hcomp
  have hbd := measureReal_norm_bilinearForm_gt_le_of_indepFun hindXY hmeasX hmeasY hmeanX hmeanY
    hmeasB hXYB p hp (fun a ↦ hLpI a.val) (fun b ↦ hLpJ b.val) hK ht
    (fun a ↦ hmomI a.val) (fun b ↦ hmomJ b.val)
  have heq_set :
      {ω | t * Real.sqrt ((minorResolvent (H ω) U z).trace.im / ((N : ℝ) ^ 2 * z.im)) <
          ‖offDiagBilinear H T z i j ω‖} =
        {ω | t * Real.sqrt (∑ a : ι, ∑ b : ι, ‖B ω a b‖ ^ 2) <
          ‖∑ a : ι, ∑ b : ι, star (X a ω) * B ω a b * Y b ω‖} := by
    ext ω
    have hbil : offDiagBilinear H T z i j ω =
        ∑ a : ι, ∑ b : ι, star (X a ω) * B ω a b * Y b ω := by
      rw [offDiagBilinear,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N ↦ a ∉ U)]
      have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a ∉ U),
          ∑ b : Fin N, H ω i a * minorResolvent (H ω) U z a b * H ω b j = 0 :=
        Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
          rw [minorResolvent_apply_of_mem_left (H ω) U z
            (not_not.mp (Finset.mem_filter.mp ha).2) b]; ring
      rw [h0, add_zero]
      refine (Finset.sum_bij (fun (a : ι) _ ↦ a.val)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
        (fun a _ ↦ ?_)).symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin N ↦ b ∉ U)]
      have h0b : ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ ¬ b ∉ U),
          H ω i a.val * minorResolvent (H ω) U z a.val b * H ω b j = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          rw [minorResolvent_apply_of_mem_right (H ω) U z a.val
            (not_not.mp (Finset.mem_filter.mp hb).2)]; ring
      rw [h0b, add_zero]
      refine Finset.sum_bij (fun (b : ι) _ ↦ b.val)
        (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
        (fun b _ ↦ ?_)
      dsimp [X, Y, B]
      have hconj : starRingEnd ℂ (((Real.sqrt N : ℝ) : ℂ) * H ω a.val i) =
          ((Real.sqrt N : ℝ) : ℂ) * H ω i a.val := by
        rw [map_mul, Complex.conj_ofReal]
        congr 1
        exact (hW.isHermitian ω).apply i a.val
      rw [hconj]
      have hcancel :
          ((Real.sqrt N : ℝ) : ℂ) * (N : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ) = 1 := by
        have : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = (N : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN_pos.le, Complex.ofReal_natCast]
        calc ((Real.sqrt N : ℝ) : ℂ) * (N : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)
            = (((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ)) * (N : ℂ)⁻¹ := by
              ring
          _ = (N : ℂ) * (N : ℂ)⁻¹ := by rw [this]
          _ = 1 := mul_inv_cancel₀ hN_ne
      calc ((Real.sqrt N : ℝ) : ℂ) * H ω i a.val *
              ((N : ℂ)⁻¹ * minorResolvent (H ω) U z a.val b.val) *
              (((Real.sqrt N : ℝ) : ℂ) * H ω b.val j)
          = (((Real.sqrt N : ℝ) : ℂ) * (N : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)) *
              (H ω i a.val * minorResolvent (H ω) U z a.val b.val * H ω b.val j) := by ring
        _ = H ω i a.val * minorResolvent (H ω) U z a.val b.val * H ω b.val j := by
            rw [hcancel, one_mul]
    have hfrob : ∑ a : ι, ∑ b : ι, ‖B ω a b‖ ^ 2 =
        (minorResolvent (H ω) U z).trace.im / ((N : ℝ) ^ 2 * z.im) := by
      have hsum_full :
          ∑ a : Fin N, ∑ b : Fin N, ‖minorResolvent (H ω) U z a b‖ ^ 2 =
            ∑ a : ι, ∑ b : ι, ‖minorResolvent (H ω) U z a.val b.val‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin N ↦ a ∉ U)]
        have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin N ↦ ¬ a ∉ U),
            ∑ b : Fin N, ‖minorResolvent (H ω) U z a b‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b _ ↦ by
            rw [minorResolvent_apply_of_mem_left (H ω) U z
              (not_not.mp (Finset.mem_filter.mp ha).2) b, norm_zero, sq, mul_zero]
        rw [h0, add_zero]
        refine (Finset.sum_bij (fun (a : ι) _ ↦ a.val)
          (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
          (fun a _ ↦ ?_)).symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin N ↦ b ∉ U)]
        have h0b : ∑ b ∈ Finset.univ.filter (fun b : Fin N ↦ ¬ b ∉ U),
            ‖minorResolvent (H ω) U z a.val b‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun b hb ↦ by
            rw [minorResolvent_apply_of_mem_right (H ω) U z a.val
              (not_not.mp (Finset.mem_filter.mp hb).2), norm_zero, sq, mul_zero]
        rw [h0b, add_zero]
        exact Finset.sum_bij (fun (b : ι) _ ↦ b.val)
          (fun b _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have hB : ∑ a : ι, ∑ b : ι, ‖B ω a b‖ ^ 2 =
          ((N : ℝ) ^ 2)⁻¹ *
            ∑ a : Fin N, ∑ b : Fin N, ‖minorResolvent (H ω) U z a b‖ ^ 2 := by
        rw [hsum_full, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [B, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      rw [hB, sum_norm_minorResolvent_sq_eq_trace_im_div (hW.isHermitian ω) U hz.ne']
      ring
    simp only [mem_ofPred_eq, hbil, hfrob]
  rwa [heq_set]

end WignerLDI

end ProbabilityTheory
