module

public import PaperLib.Analysis.Spectral.FormPerturbation

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Cluster-Robust Rayleigh–Ritz Eigenvalue Bounds

Variational projection theory and cluster-robust relative eigenvalue error bounds for the
Rayleigh–Ritz method on pairs of symmetric bilinear forms `(a, b)` over real vector spaces
(Knyazev–Osborn, *SIAM J. Numer. Anal.* 43 (2006), 2647–2667, Theorem 3.1):

* **`a`-Orthogonal Ritz Projections (`IsRitzProjOn`)**: characterization, uniqueness, and
  existence on finite-dimensional subspaces whenever `a` is strictly positive definite on `V_h`;
  exact `a`-Pythagorean identity, best `a`-energy approximation, idempotence on `V_h`, `a`-symmetry
  on `V`, and injectivity / `finrank` preservation on subspaces where the `a`-projection remainder
  is strictly smaller than the ambient `a`-energy.
* **Ritz Subspace Monotonicity**: `courantFischer_le_of_submodule_le` for `V_h ≤ V` when `a` is
  nonnegative and `b` is strictly positive definite on `V`, plus strict positivity
  `courantFischer_pos_of_posDefOn` on finite-dimensional subspaces.
* **Knyazev–Osborn Cluster-Robust Relative Eigenvalue Error Bound**: for `b`-orthonormal
  generalized eigenvectors `ψ : Fin (j + 1) → X` in `V` with positive monotone eigenvalues
  `0 < lam 0 ≤ ... ≤ lam j` spanning `E_j = Submodule.span ℝ (Set.range ψ)`, any subspace
  `V_h ≤ V` and Ritz projection `P_a` (or any finite-dimensional `V_h ≤ V` with
  `(a.courantFischerSet b V_h j).Nonempty` and arbitrary map `Q : X → X` mapping `E_j` into `V_h`)
  satisfies `a.courantFischer b V_h j - lam (Fin.last j) ≤ δ * a.courantFischer b V_h j` and
  `(a.courantFischer b V_h j - lam (Fin.last j)) / a.courantFischer b V_h j ≤ δ` whenever
  `∀ v ∈ E_j, a (v - Q v) (v - Q v) ≤ δ * a v v` (`0 ≤ δ`), completely free of spectral-gap
  denominators within the cluster `lam 0, ..., lam j` (and moreover
  `0 ≤ a.courantFischer b V_h j - lam (Fin.last j)` whenever `lam (Fin.last j)` bounds the
  Rayleigh quotient from below on the `b`-orthogonal complement of `ψ 0, ..., ψ (j - 1)` in `V`).
* **Norm-Equivalence Corollary**: two-sided norm equivalence `c₁ * ‖u‖ ^ 2 ≤ a u u ≤ c₂ * ‖u‖ ^ 2`
  on `V` and `‖v - Q v‖ ^ 2 ≤ η * ‖v‖ ^ 2` on `E_j` imply
  `(a.courantFischer b V_h j - lam (Fin.last j)) / a.courantFischer b V_h j ≤ (c₂ / c₁) * η`.
* **Concrete `Fin 2 → ℝ` and `Fin 3 → ℝ` Witnesses**: positive and negative `[Nontrivial]`
  witnesses for `IsRitzProjOn` on `Fin 2 → ℝ`, and a `Fin 3 → ℝ` clustered-eigenvalue family
  `(1, 1 + ε, 10)` demonstrating `ε`-independent relative error as `ε → 0⁺`.

## Main declarations

* Ritz projection API: `IsRitzProjOn`, `isRitzProjOn_def`, `isRitzProjOn_iff`,
  `IsRitzProjOn.apply_mem`, `IsRitzProjOn.sub_ortho`, `IsRitzProjOn.apply_eq_self_of_mem`,
  `IsRitzProjOn.idem`, `IsRitzProjOn.eq_of_posDefOn`, `exists_isRitzProjOn_of_finite`,
  `apply_self_eq_add_sub_of_isRitzProjOn`, `apply_ritzProj_le_self`, `apply_sub_ritzProj_le`,
  `apply_ritzProj_symm_on`, `injective_domRestrict_of_isRitzProjOn`,
  `finrank_map_eq_of_isRitzProjOn`.
* Ritz monotonicity & Knyazev–Osborn bounds: `courantFischer_le_of_submodule_le`,
  `courantFischer_pos_of_posDefOn`, `knyazev_osborn_eigenvalue_sub_le_of_isRitzProjOn`,
  `knyazev_osborn_relative_eigenvalue_bound_of_isRitzProjOn`,
  `knyazev_osborn_two_sided_bound_of_isRitzProjOn`,
  `knyazev_osborn_relative_eigenvalue_bound_of_map`,
  `knyazev_osborn_two_sided_bound_of_map`,
  `knyazev_osborn_relative_eigenvalue_bound_of_norm_equiv`,
  `knyazev_osborn_two_sided_bound_of_norm_equiv`.
* Concrete witnesses: `exists_isRitzProjOn_fin2`, `exists_not_isRitzProjOn_fin2`,
  `diagBilinFormFin3`, `witness_cluster_robust_fin3`.
-/

@[expose] public section

open LinearMap (BilinForm)

namespace LinearMap.BilinForm

/-! ### `a`-Orthogonal Ritz Projections -/

section RitzProjection

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A linear map `P_a : X →ₗ[ℝ] X` is an `a`-orthogonal Ritz projection onto a submodule `V_h` if
`P_a v ∈ V_h` and `a (v - P_a v) w = 0` for all `v : X` and `w ∈ V_h`. -/
def IsRitzProjOn (a : BilinForm ℝ X) (V_h : Submodule ℝ X) (P_a : X →ₗ[ℝ] X) : Prop :=
  ∀ v, P_a v ∈ V_h ∧ ∀ w ∈ V_h, a (v - P_a v) w = 0

lemma isRitzProjOn_def (a : BilinForm ℝ X) (V_h : Submodule ℝ X) (P_a : X →ₗ[ℝ] X) :
    a.IsRitzProjOn V_h P_a = (∀ v, P_a v ∈ V_h ∧ ∀ w ∈ V_h, a (v - P_a v) w = 0) := rfl

@[simp, grind =]
lemma isRitzProjOn_iff (a : BilinForm ℝ X) (V_h : Submodule ℝ X) (P_a : X →ₗ[ℝ] X) :
    a.IsRitzProjOn V_h P_a ↔ ∀ v, P_a v ∈ V_h ∧ ∀ w ∈ V_h, a (v - P_a v) w = 0 := Iff.rfl

variable {a : BilinForm ℝ X} {V_h V E : Submodule ℝ X} {P_a Q_a : X →ₗ[ℝ] X}

lemma IsRitzProjOn.apply_mem (hP : a.IsRitzProjOn V_h P_a) (v : X) : P_a v ∈ V_h := (hP v).1

lemma IsRitzProjOn.sub_ortho (hP : a.IsRitzProjOn V_h P_a) (v : X) {w : X} (hw : w ∈ V_h) :
    a (v - P_a v) w = 0 := (hP v).2 w hw

lemma IsRitzProjOn.ortho_sub (hP : a.IsRitzProjOn V_h P_a) (hVh : V_h ≤ V)
    (ha_symm : ∀ u ∈ V, ∀ w ∈ V, a u w = a w u) {v : X} (hv : v ∈ V)
    {w : X} (hw : w ∈ V_h) : a w (v - P_a v) = 0 := by
  rw [ha_symm w (hVh hw) (v - P_a v) (V.sub_mem hv (hVh (hP.apply_mem v)))]
  exact hP.sub_ortho v hw

/-- Any `a`-Ritz projection onto `V_h` fixes every vector in `V_h` whenever `a` is strictly
positive definite on `V_h`. -/
lemma IsRitzProjOn.apply_eq_self_of_mem (hP : a.IsRitzProjOn V_h P_a) (ha_pos : a.IsPosDefOn V_h)
    {w : X} (hw : w ∈ V_h) : P_a w = w := by
  have hmem : w - P_a w ∈ V_h := V_h.sub_mem hw (hP.apply_mem w)
  exact (sub_eq_zero.mp (ha_pos.eq_zero_of_nonpos hmem (hP.sub_ortho w hmem).le)).symm

/-- Idempotence of an `a`-Ritz projection onto `V_h` when `a` is strictly positive definite on
`V_h`. -/
lemma IsRitzProjOn.idem (hP : a.IsRitzProjOn V_h P_a) (ha_pos : a.IsPosDefOn V_h) (v : X) :
    P_a (P_a v) = P_a v :=
  hP.apply_eq_self_of_mem ha_pos (hP.apply_mem v)

/-- Uniqueness of the `a`-orthogonal Ritz projection onto `V_h` when `a` is strictly positive
definite on `V_h`. -/
lemma IsRitzProjOn.eq_of_posDefOn (hP : a.IsRitzProjOn V_h P_a) (hQ : a.IsRitzProjOn V_h Q_a)
    (ha_pos : a.IsPosDefOn V_h) : P_a = Q_a := by
  ext v
  have hmem : P_a v - Q_a v ∈ V_h := V_h.sub_mem (hP.apply_mem v) (hQ.apply_mem v)
  have h1 := hP.sub_ortho v hmem; have h2 := hQ.sub_ortho v hmem
  simp only [map_sub, LinearMap.sub_apply] at h1 h2
  exact sub_eq_zero.mp (ha_pos.eq_zero_of_nonpos hmem
    (by simp only [map_sub, LinearMap.sub_apply]; linarith))

/-- Existence of an `a`-orthogonal Ritz projection onto any finite-dimensional submodule `V_h`
on which `a` is strictly positive definite. -/
theorem exists_isRitzProjOn_of_finite (a : BilinForm ℝ X) (V_h : Submodule ℝ X)
    [Module.Finite ℝ V_h] (ha_pos : a.IsPosDefOn V_h) :
    ∃ P_a : X →ₗ[ℝ] X, a.IsRitzProjOn V_h P_a := by
  let B : Module.Basis _ ℝ V_h := Module.Free.chooseBasis ℝ V_h
  let Φ : V_h →ₗ[ℝ] Module.Dual ℝ V_h := a.restrict V_h
  have hInj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
    have hu0 : a u.val u.val = 0 := by
        simpa [Φ] using DFunLike.congr_fun (LinearMap.mem_ker.mp hu) u
    exact Subtype.ext (ha_pos.eq_zero_of_nonpos u.property hu0.le)
  have hDim : Module.finrank ℝ V_h = Module.finrank ℝ (Module.Dual ℝ V_h) := by
    rw [Module.finrank_eq_card_basis B, Module.finrank_eq_card_basis B.dualBasis]
  let eΦ : V_h ≃ₗ[ℝ] Module.Dual ℝ V_h :=
    LinearEquiv.ofBijective Φ ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hDim).mp hInj⟩
  let R : X →ₗ[ℝ] Module.Dual ℝ V_h :=
    { toFun := fun v ↦ (a v).domRestrict V_h, map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  refine ⟨V_h.subtype.comp (eΦ.symm.toLinearMap.comp R), fun v ↦ ⟨(eΦ.symm
      (R v)).property, fun w hw ↦ ?_⟩⟩
  set u : V_h := eΦ.symm (R v)
  have hu : Φ u = R v := eΦ.apply_symm_apply (R v)
  have hval : a u.val w = a v w := by simpa [Φ, R] using DFunLike.congr_fun hu ⟨w, hw⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.coe_subtype,
    map_sub, LinearMap.sub_apply]
  exact sub_eq_zero.mpr hval.symm

/-- Exact `a`-Pythagorean identity for an `a`-Ritz projection onto `V_h ≤ V`:
`a v v = a (P_a v) (P_a v) + a (v - P_a v) (v - P_a v)` for all `v ∈ V`. -/
theorem apply_self_eq_add_sub_of_isRitzProjOn (hP : a.IsRitzProjOn V_h P_a) (hVh : V_h ≤ V)
    (ha_symm : ∀ u ∈ V, ∀ w ∈ V, a u w = a w u) {v : X} (hv : v ∈ V) :
    a v v = a (P_a v) (P_a v) + a (v - P_a v) (v - P_a v) := by
  rw [show a v v = a (P_a v + (v - P_a v)) (P_a v + (v - P_a v)) by rw [add_sub_cancel]]
  simp only [map_add, LinearMap.add_apply, hP.sub_ortho v (hP.apply_mem v),
    hP.ortho_sub hVh ha_symm hv (hP.apply_mem v)]
  ring

/-- Energy contraction of the `a`-Ritz projection on `V` when `a` is nonnegative on `V`. -/
lemma apply_ritzProj_le_self (hP : a.IsRitzProjOn V_h P_a) (hVh : V_h ≤ V)
    (ha_symm : ∀ u ∈ V, ∀ w ∈ V, a u w = a w u) (ha_nonneg : a.IsNonnegOn V) {v : X}
    (hv : v ∈ V) : a (P_a v) (P_a v) ≤ a v v := by
  rw [apply_self_eq_add_sub_of_isRitzProjOn hP hVh ha_symm hv]
  linarith [ha_nonneg (v - P_a v) (V.sub_mem hv (hVh (hP.apply_mem v)))]

/-- Best `a`-energy approximation property of the `a`-Ritz projection onto `V_h ≤ V`: for every
`v ∈ V` and `w ∈ V_h`, `a (v - P_a v) (v - P_a v) ≤ a (v - w) (v - w)` whenever `a` is symmetric on
`V` and nonnegative on `V_h`. -/
theorem apply_sub_ritzProj_le (hP : a.IsRitzProjOn V_h P_a) (hVh : V_h ≤ V)
    (ha_symm : ∀ u ∈ V, ∀ w ∈ V, a u w = a w u) (ha_nonneg : a.IsNonnegOn V_h)
    {v : X} (hv : v ∈ V) {w : X} (hw : w ∈ V_h) :
    a (v - P_a v) (v - P_a v) ≤ a (v - w) (v - w) := by
  set z : X := P_a v - w
  have hz : z ∈ V_h := V_h.sub_mem (hP.apply_mem v) hw
  have hexp : a (v - w) (v - w) = a (v - P_a v) (v - P_a v) + a z z := by
    rw [show v - w = (v - P_a v) + z by simp [z]]
    simp only [map_add, LinearMap.add_apply, hP.sub_ortho v hz, hP.ortho_sub hVh ha_symm hv hz]
    ring
  linarith [ha_nonneg z hz]

/-- Symmetry of an `a`-Ritz projection on `V`: `a (P_a u) v = a u (P_a v)` for all `u : X` and
`v ∈ V`. -/
theorem apply_ritzProj_symm_on (hP : a.IsRitzProjOn V_h P_a) (hVh : V_h ≤ V)
    (ha_symm : ∀ u ∈ V, ∀ w ∈ V, a u w = a w u) (u : X) {v : X} (hv : v ∈ V) :
    a (P_a u) v = a u (P_a v) := by
  have h1 := hP.sub_ortho u (hP.apply_mem v)
  have h2 := hP.ortho_sub hVh ha_symm hv (hP.apply_mem u)
  simp only [map_sub, LinearMap.sub_apply] at h1 h2; linarith

/-- Injectivity of the restriction `P_a.domRestrict E` on any subspace `E` where every nonzero
vector satisfies `a (v - P_a v) (v - P_a v) < a v v`. -/
lemma injective_domRestrict_of_isRitzProjOn (P_a : X →ₗ[ℝ] X)
    (hlt : ∀ v ∈ E, v ≠ 0 → a (v - P_a v) (v - P_a v) < a v v) :
    Function.Injective (P_a.domRestrict E) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv; by_contra hvne
  have hstrict := hlt v.val v.property (fun h ↦ hvne (Subtype.ext h))
  rw [show P_a v.val = 0 from LinearMap.mem_ker.mp hv, sub_zero] at hstrict
  exact lt_irrefl _ hstrict

/-- Dimension preservation under `P_a` on any subspace `E` where every nonzero vector satisfies
`a (v - P_a v) (v - P_a v) < a v v`. -/
lemma finrank_map_eq_of_isRitzProjOn (P_a : X →ₗ[ℝ] X)
    (hlt : ∀ v ∈ E, v ≠ 0 → a (v - P_a v) (v - P_a v) < a v v) :
    Module.finrank ℝ (E.map P_a) = Module.finrank ℝ E := by
  rw [← LinearMap.range_domRestrict E P_a]
  exact (LinearEquiv.ofInjective (P_a.domRestrict E)
    (injective_domRestrict_of_isRitzProjOn P_a hlt)).symm.finrank_eq

end RitzProjection

/-! ### Ritz Subspace Monotonicity and Knyazev–Osborn Cluster-Robust Error Bounds -/

section MonotonicityAndHelpers

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Ritz subspace monotonicity of Courant–Fischer eigenvalues: if `V_h ≤ V`, `a` is nonnegative on
`V`, `b` is strictly positive definite on `V`, and `(a.courantFischerSet b V_h k).Nonempty`, then
`a.courantFischer b V k ≤ a.courantFischer b V_h k`. -/
theorem courantFischer_le_of_submodule_le {a b : BilinForm ℝ X} {V_h V : Submodule ℝ X} {k : ℕ}
    (hVh : V_h ≤ V) (ha : a.IsNonnegOn V) (hb : b.IsPosDefOn V)
    (hne : (a.courantFischerSet b V_h k).Nonempty) :
    a.courantFischer b V k ≤ a.courantFischer b V_h k :=
  a.courantFischer_le_of_le hVh hne (bddBelow_courantFischerSet_of_nonneg ha hb k)

/-- Strict positivity of the `k`-th Courant–Fischer eigenvalue on any finite-dimensional submodule
`V_h` where `a` and `b` are strictly positive definite and `(a.courantFischerSet b V_h k).Nonempty`.
-/
lemma courantFischer_pos_of_posDefOn {a b : BilinForm ℝ X} {V_h : Submodule ℝ X}
    [Module.Finite ℝ V_h] {k : ℕ} (ha : a.IsPosDefOn V_h) (hb : b.IsPosDefOn V_h)
    (hne : (a.courantFischerSet b V_h k).Nonempty) :
    0 < a.courantFischer b V_h k := by
  obtain ⟨C, hC⟩ := bddAbove_subspaceRayleighSet_of_finite (a := b) ha
  have hC_pos : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right C 1)
  refine lt_of_lt_of_le (inv_pos.mpr hC_pos) (le_csInf hne ?_)
  rintro _ ⟨W, ⟨hWVh, _, hDimW⟩, rfl⟩
  obtain ⟨u, huW, hune⟩ := exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  have hbu_le : b u u / a u u ≤ max C 1 := (hC ⟨u, ⟨hWVh huW, hune⟩, rfl⟩).trans (le_max_left C 1)
  have hm : (max C 1)⁻¹ ≤ a.rayleighQuotient b u := by
    rw [rayleighQuotient_def, inv_eq_one_div, div_le_div_iff₀ hC_pos (hb u (hWVh huW) hune),
      one_mul, mul_comm]
    exact (div_le_iff₀ (ha u (hWVh huW) hune)).mp hbu_le
  exact hm.trans (le_subspaceRayleighSup_of_mem (hb.mono hWVh) huW hune)

private lemma bessel_sum_sq_le_of_b_orthonormal {b : BilinForm ℝ X} {V : Submodule ℝ X} {n : ℕ}
    {ψ : Fin n → X} (hb_symm : ∀ u ∈ V, ∀ v ∈ V, b u v = b v u) (hb_nonneg : b.IsNonnegOn V)
    (hψV : ∀ l, ψ l ∈ V) (hortho : ∀ l m, b (ψ l) (ψ m) = if l = m then 1 else 0)
    {w : X} (hw : w ∈ V) : ∑ l : Fin n, (b w (ψ l)) ^ 2 ≤ b w w := by
  set s : X := ∑ l : Fin n, b w (ψ l) • ψ l
  have hsV : s ∈ V := V.sum_mem fun l _ ↦ V.smul_mem (b w (ψ l)) (hψV l)
  have hws : b w s = ∑ l : Fin n, (b w (ψ l)) ^ 2 := by
    simp only [s, map_sum, map_smul, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hss : b s s = ∑ l : Fin n, (b w (ψ l)) ^ 2 :=
    b_apply_sum_smul_of_b_orthonormal hortho (fun l ↦ b w (ψ l))
  have hexp : b (w - s) (w - s) = b w w - ∑ l : Fin n, (b w (ψ l)) ^ 2 := by
    simp only [map_sub, LinearMap.sub_apply, hws, hb_symm s hsV w hw, hss]; ring
  linarith [hb_nonneg (w - s) (V.sub_mem hw hsV)]

private lemma knyazev_osborn_a_ortho_sum_le {a b : BilinForm ℝ X} {V : Submodule ℝ X} {j : ℕ}
    {ψ : Fin (j + 1) → X} {lam : Fin (j + 1) → ℝ}
    (hb_symm : ∀ u ∈ V, ∀ v ∈ V, b u v = b v u) (hb_nonneg : b.IsNonnegOn V)
    (hψV : ∀ l, ψ l ∈ V) (heig : ∀ l, ∀ v ∈ V, a (ψ l) v = lam l * b (ψ l) v)
    (hortho : ∀ l m, b (ψ l) (ψ m) = if l = m then 1 else 0)
    (hlam_pos : ∀ l, 0 < lam l) (hlam_mono : Monotone lam) {w : X} (hw : w ∈ V) :
    ∑ l : Fin (j + 1), (a ((Real.sqrt (lam l))⁻¹ • ψ l) w) ^ 2 ≤ lam (Fin.last j) * b w w := by
  have hterm : ∀ l : Fin (j + 1),
      (a ((Real.sqrt (lam l))⁻¹ • ψ l) w) ^ 2 ≤ lam (Fin.last j) * (b w (ψ l)) ^ 2 := fun l ↦ by
    have hpos : 0 < lam l := hlam_pos l
    have hsq : (a ((Real.sqrt (lam l))⁻¹ • ψ l) w) ^ 2 = lam l * (b w (ψ l)) ^ 2 := by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, heig l w hw, hb_symm (ψ l) (hψV l) w hw]
      calc ((Real.sqrt (lam l))⁻¹ * (lam l * b w (ψ l))) ^ 2
          = ((Real.sqrt (lam l)) ^ 2)⁻¹ * (lam l) ^ 2 * (b w (ψ l)) ^ 2 := by ring
        _ = (lam l)⁻¹ * (lam l) ^ 2 * (b w (ψ l)) ^ 2 := by rw [Real.sq_sqrt hpos.le]
        _ = lam l * (b w (ψ l)) ^ 2 := by field_simp [hpos.ne']
    exact hsq ▸ mul_le_mul_of_nonneg_right (hlam_mono (Fin.le_last l)) (sq_nonneg _)
  calc ∑ l : Fin (j + 1), (a ((Real.sqrt (lam l))⁻¹ • ψ l) w) ^ 2
      ≤ ∑ l : Fin (j + 1), lam (Fin.last j) * (b w (ψ l)) ^ 2 := Finset.sum_le_sum fun l _ ↦ hterm l
    _ = lam (Fin.last j) * ∑ l : Fin (j + 1), (b w (ψ l)) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ lam (Fin.last j) * b w w := mul_le_mul_of_nonneg_left
        (bessel_sum_sq_le_of_b_orthonormal hb_symm hb_nonneg hψV hortho hw)
        (hlam_pos (Fin.last j)).le

end MonotonicityAndHelpers

section KnyazevOsborn

variable {X : Type*} [AddCommGroup X] [Module ℝ X]
  {a b : BilinForm ℝ X} {V_h V : Submodule ℝ X} {j : ℕ}
  {ψ : Fin (j + 1) → X} {lam : Fin (j + 1) → ℝ}

/-- **Knyazev–Osborn Cluster-Robust Eigenvalue Upper Error Bound** (Ritz-projection difference
form): for `b`-orthonormal generalized eigenvectors `ψ : Fin (j + 1) → X` in `V` with positive
monotone eigenvalues `0 < lam 0 ≤ ... ≤ lam j`, if `V_h ≤ V` and `P_a` is an `a`-Ritz projection
onto `V_h` satisfying `a (v - P_a v) (v - P_a v) ≤ δ * a v v` on `Submodule.span ℝ (Set.range ψ)`,
then `a.courantFischer b V_h j - lam (Fin.last j) ≤ δ * a.courantFischer b V_h j` without any
orthogonal-complement lower-bound hypothesis on `V` or spectral-gap assumption within the
cluster. -/
theorem knyazev_osborn_eigenvalue_sub_le_of_isRitzProjOn {P_a : X →ₗ[ℝ] X} {δ : ℝ}
    (hVh : V_h ≤ V) (ha_symm : ∀ u ∈ V, ∀ v ∈ V, a u v = a v u)
    (hb_symm : ∀ u ∈ V, ∀ v ∈ V, b u v = b v u) (ha_pos : a.IsPosDefOn V) (hb_pos : b.IsPosDefOn V)
    (hψV : ∀ l, ψ l ∈ V) (heig : ∀ l, ∀ v ∈ V, a (ψ l) v = lam l * b (ψ l) v)
    (hortho : ∀ l m, b (ψ l) (ψ m) = if l = m then 1 else 0)
    (hlam_pos : ∀ l, 0 < lam l) (hlam_mono : Monotone lam)
    (hP : a.IsRitzProjOn V_h P_a)
    (hδ : ∀ v ∈ Submodule.span ℝ (Set.range ψ), a (v - P_a v) (v - P_a v) ≤ δ * a v v) :
    a.courantFischer b V_h j - lam (Fin.last j) ≤ δ * a.courantFischer b V_h j := by
  set Λ_j := a.courantFischer b V_h j
  have hΛ_nonneg : 0 ≤ Λ_j := courantFischer_nonneg (ha_pos.mono hVh).isNonnegOn (hb_pos.mono hVh) j
  by_cases hδ1 : 1 ≤ δ
  · nlinarith [hlam_pos (Fin.last j), mul_le_mul_of_nonneg_right hδ1 hΛ_nonneg]
  push Not at hδ1
  have h1mδ : 0 < 1 - δ := sub_pos.mpr hδ1
  set E_j : Submodule ℝ X := Submodule.span ℝ (Set.range ψ)
  have hEj_le : E_j ≤ V := Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hψV l)
  have hlt : ∀ v ∈ E_j, v ≠ 0 → a (v - P_a v) (v - P_a v) < a v v := fun v hv hvne ↦
    lt_of_le_of_lt (hδ v hv) (by nlinarith [ha_pos v (hEj_le hv) hvne])
  set W_h : Submodule ℝ X := E_j.map P_a
  have hWh_le : W_h ≤ V_h := by rintro _ ⟨v, _, rfl⟩; exact hP.apply_mem v
  have hFinEj : Module.Finite ℝ E_j := Module.Finite.span_of_finite ℝ (Set.finite_range ψ)
  have hFinWh : Module.Finite ℝ W_h := Module.Finite.map E_j P_a
  have hDimWh : Module.finrank ℝ W_h = j + 1 := (finrank_map_eq_of_isRitzProjOn P_a hlt).trans <| by
    rw [finrank_span_eq_card (linearIndependent_of_b_orthonormal b hortho), Fintype.card_fin]
  let φ : Fin (j + 1) → X := fun l ↦ (Real.sqrt (lam l))⁻¹ • ψ l
  have hφ_ortho : ∀ l m, a (φ l) (φ m) = if l = m then 1 else 0 := fun l m ↦ by
    dsimp only [φ]
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
      heig l (ψ m) (hψV m), hortho l m]
    by_cases hlm : l = m
    · subst hlm; have hpos : 0 < lam l := hlam_pos l; simp only [↓reduceIte, mul_one]
      calc (Real.sqrt (lam l))⁻¹ * ((Real.sqrt (lam l))⁻¹ * lam l)
          = (Real.sqrt (lam l) * Real.sqrt (lam l))⁻¹ * lam l := by ring
        _ = (lam l)⁻¹ * lam l := by rw [Real.mul_self_sqrt hpos.le]
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    · simp [hlm]
  have hWh_bound : ∀ w ∈ W_h, a w w ≤ (lam (Fin.last j) / (1 - δ)) * b w w := by
    rintro w ⟨v, hvEj, rfl⟩
    by_cases hPv : P_a v = 0
    · simp [hPv]
    have hvV : v ∈ V := hEj_le hvEj
    have hPvV : P_a v ∈ V := hVh (hP.apply_mem v)
    have ha_Pv_pos : 0 < a (P_a v) (P_a v) := ha_pos (P_a v) hPvV hPv
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hvEj
    let d : Fin (j + 1) → ℝ := fun l ↦ c l * Real.sqrt (lam l)
    have hv_eq : ∑ l, c l • ψ l = ∑ l, d l • φ l := Finset.sum_congr rfl fun l _ ↦ by
      dsimp only [d, φ]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam_pos l)).ne', mul_one]
    set w₀ : X := P_a (∑ l, d l • φ l)
    have ha_vw_eq : a w₀ w₀ = ∑ l, d l * a (φ l) w₀ := by
      have ho : a (∑ l, d l • φ l - w₀) w₀ = 0 := hP.sub_ortho _ (hP.apply_mem _)
      simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at ho
      rw [← ho, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hcs : (a w₀ w₀) ^ 2 ≤
        a (∑ l, d l • φ l) (∑ l, d l • φ l) * (lam (Fin.last j) * b w₀ w₀) := by
      rw [ha_vw_eq, show a (∑ l, d l • φ l) (∑ l, d l • φ l) = ∑ l, (d l) ^ 2 by
        simpa using b_apply_sum_smul_of_b_orthonormal hφ_ortho d]
      exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ d (fun l ↦ a (φ l) w₀)).trans <|
        mul_le_mul_of_nonneg_left
          (knyazev_osborn_a_ortho_sum_le hb_symm hb_pos.isNonnegOn hψV heig hortho hlam_pos
            hlam_mono (by change P_a (∑ l, d l • φ l) ∈ V; rwa [← hv_eq]))
          (Finset.sum_nonneg fun l _ ↦ sq_nonneg (d l))
    rw [hv_eq] at hvEj hvV hPvV ha_Pv_pos ⊢
    change a w₀ w₀ ≤ lam (Fin.last j) / (1 - δ) * b w₀ w₀
    have hpyth := apply_self_eq_add_sub_of_isRitzProjOn hP hVh ha_symm hvV
    have h1mδ_le : (1 - δ) * a (∑ l, d l • φ l) (∑ l, d l • φ l) ≤ a w₀ w₀ := by
      linarith [hδ _ hvEj]
    have hstep1 := mul_le_mul_of_nonneg_left hcs h1mδ.le
    have hstep2 := mul_le_mul_of_nonneg_right h1mδ_le
      (mul_nonneg (hlam_pos (Fin.last j)).le (hb_pos.isNonnegOn _ hPvV))
    have hstep3 : (1 - δ) * a w₀ w₀ ≤ lam (Fin.last j) * b w₀ w₀ :=
      le_of_mul_le_mul_right (by nlinarith) ha_Pv_pos
    rwa [div_mul_eq_mul_div, le_div_iff₀' h1mδ]
  linarith [(le_div_iff₀ h1mδ).mp <| courantFischer_le_of_subspace hWh_le hDimWh (hb_pos.mono hVh)
    (bddBelow_courantFischerSet_of_nonneg (ha_pos.mono hVh).isNonnegOn (hb_pos.mono hVh) j)
    hWh_bound]

/-- **Knyazev–Osborn Cluster-Robust Relative Eigenvalue Error Bound** (Ritz-projection quotient
form): under the hypotheses of `knyazev_osborn_eigenvalue_sub_le_of_isRitzProjOn` and
`0 < a.courantFischer b V_h j`,
`(a.courantFischer b V_h j - lam (Fin.last j)) / a.courantFischer b V_h j ≤ δ`. -/
theorem knyazev_osborn_relative_eigenvalue_bound_of_isRitzProjOn {P_a : X →ₗ[ℝ] X} {δ : ℝ}
    (hVh : V_h ≤ V) (ha_symm : ∀ u ∈ V, ∀ v ∈ V, a u v = a v u)
    (hb_symm : ∀ u ∈ V, ∀ v ∈ V, b u v = b v u) (ha_pos : a.IsPosDefOn V) (hb_pos : b.IsPosDefOn V)
    (hψV : ∀ l, ψ l ∈ V) (heig : ∀ l, ∀ v ∈ V, a (ψ l) v = lam l * b (ψ l) v)
    (hortho : ∀ l m, b (ψ l) (ψ m) = if l = m then 1 else 0)
    (hlam_pos : ∀ l, 0 < lam l) (hlam_mono : Monotone lam)
    (hP : a.IsRitzProjOn V_h P_a) (hΛ_pos : 0 < a.courantFischer b V_h j)
    (hδ : ∀ v ∈ Submodule.span ℝ (Set.range ψ), a (v - P_a v) (v - P_a v) ≤ δ * a v v) :
    (a.courantFischer b V_h j - lam (Fin.last j)) / a.courantFischer b V_h j ≤ δ :=
  (div_le_iff₀ hΛ_pos).mpr <| knyazev_osborn_eigenvalue_sub_le_of_isRitzProjOn hVh ha_symm hb_symm
    ha_pos hb_pos hψV heig hortho hlam_pos hlam_mono hP hδ

/-- **Two-Sided Knyazev–Osborn Cluster-Robust Eigenvalue Bound** (Ritz-projection form): when
`lam (Fin.last j)` also satisfies the Courant–Fischer orthogonal-complement lower bound on `V`,
the Ritz eigenvalue satisfies `0 ≤ a.courantFischer b V_h j - lam (Fin.last j)`,
`0 < a.courantFischer b V_h j`, and
`(a.courantFischer b V_h j - lam (Fin.last j)) / a.courantFischer b V_h j ≤ δ`. -/
theorem knyazev_osborn_two_sided_bound_of_isRitzProjOn {P_a : X →ₗ[ℝ] X} {δ : ℝ}
    (hVh : V_h ≤ V) (ha_symm : ∀ u ∈ V, ∀ v ∈ V, a u v = a v u)
    (hb_symm : ∀ u ∈ V, ∀ v ∈ V, b u v = b v u) (ha_pos : a.IsPosDefOn V) (hb_pos : b.IsPosDefOn V)
    (hψV : ∀ l, ψ l ∈ V) (heig : ∀ l, ∀ v ∈ V, a (ψ l) v = lam l * b (ψ l) v)
    (hortho : ∀ l m, b (ψ l) (ψ m) = if l = m then 1 else 0)
    (hComp : ∀ v ∈ V, (∀ i : Fin j, b (ψ i.castSucc) v = 0) → lam (Fin.last j) * b v v ≤ a v v)
    (hlam_pos : ∀ l, 0 < lam l) (hlam_mono : Monotone lam)
    (hne : (a.courantFischerSet b V_h j).Nonempty)
    (hP : a.IsRitzProjOn V_h P_a)
    (hδ : ∀ v ∈ Submodule.span ℝ (Set.range ψ), a (v - P_a v) (v - P_a v) ≤ δ * a v v) :
    0 ≤ a.courantFischer b V_h j - lam (Fin.last j) ∧ 0 < a.courantFischer b V_h j ∧
      (a.courantFischer b V_h j - lam (Fin.last j)) / a.courantFischer b V_h j ≤ δ := by
  have hcf_eq := courantFischer_eq_eigenvalue_of_b_orthonormal hb_pos hlam_mono
    (fun l ↦ ⟨hψV l, heig l⟩) hortho hComp
  have hmono : lam (Fin.last j) ≤ a.courantFischer b V_h j :=
    hcf_eq ▸ courantFischer_le_of_submodule_le hVh ha_pos.isNonnegOn hb_pos hne
  have hΛ_pos : 0 < a.courantFischer b V_h j := lt_of_lt_of_le (hlam_pos (Fin.last j)) hmono
  exact ⟨sub_nonneg.mpr hmono, hΛ_pos,
    knyazev_osborn_relative_eigenvalue_bound_of_isRitzProjOn hVh ha_symm hb_symm ha_pos hb_pos
      hψV heig hortho hlam_pos hlam_mono hP hΛ_pos hδ⟩

/-! ### Arbitrary-Projector and Norm-Equivalence Corollaries -/

/-- **Projection-Free Knyazev–Osborn Relative Eigenvalue Bound** for any finite-dimensional Ritz
subspace `V_h ≤ V` and any (not necessarily linear) map `Q : X → X` mapping
`Submodule.span ℝ (Set.range ψ)` into `V_h`. -/
theorem knyazev_osborn_relative_eigenvalue_bound_of_map [Module.Finite ℝ V_h] {Q : X → X} {δ : ℝ}
    (hVh : V_h ≤ V) (ha_symm : ∀ u ∈ V, ∀ v ∈ V, a u v = a v u)
    (hb_symm : ∀ u ∈ V, ∀ v ∈ V, b u v = b v u) (ha_pos : a.IsPosDefOn V) (hb_pos : b.IsPosDefOn V)
    (hψV : ∀ l, ψ l ∈ V) (heig : ∀ l, ∀ v ∈ V, a (ψ l) v = lam l * b (ψ l) v)
    (hortho : ∀ l m, b (ψ l) (ψ m) = if l = m then 1 else 0)
    (hlam_pos : ∀ l, 0 < lam l) (hlam_mono : Monotone lam)
    (hne : (a.courantFischerSet b V_h j).Nonempty)
    (hQ_mem : ∀ v ∈ Submodule.span ℝ (Set.range ψ), Q v ∈ V_h)
    (hQ_err : ∀ v ∈ Submodule.span ℝ (Set.range ψ), a (v - Q v) (v - Q v) ≤ δ * a v v) :
    0 < a.courantFischer b V_h j ∧
      (a.courantFischer b V_h j - lam (Fin.last j)) / a.courantFischer b V_h j ≤ δ := by
  obtain ⟨P_a, hP⟩ := exists_isRitzProjOn_of_finite a V_h (ha_pos.mono hVh)
  have hEj_le : Submodule.span ℝ (Set.range ψ) ≤ V :=
    Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hψV l)
  have hΛ_pos : 0 < a.courantFischer b V_h j :=
    courantFischer_pos_of_posDefOn (ha_pos.mono hVh) (hb_pos.mono hVh) hne
  exact ⟨hΛ_pos,
    knyazev_osborn_relative_eigenvalue_bound_of_isRitzProjOn hVh ha_symm hb_symm ha_pos hb_pos
      hψV heig hortho hlam_pos hlam_mono hP hΛ_pos fun v hv ↦
        (apply_sub_ritzProj_le hP hVh ha_symm (ha_pos.mono hVh).isNonnegOn (hEj_le hv)
          (hQ_mem v hv)).trans (hQ_err v hv)⟩

/-- **Two-Sided Projection-Free Knyazev–Osborn Bound** for an arbitrary map `Q : X → X` into a
finite-dimensional subspace `V_h ≤ V`. -/
theorem knyazev_osborn_two_sided_bound_of_map [Module.Finite ℝ V_h] {Q : X → X} {δ : ℝ}
    (hVh : V_h ≤ V) (ha_symm : ∀ u ∈ V, ∀ v ∈ V, a u v = a v u)
    (hb_symm : ∀ u ∈ V, ∀ v ∈ V, b u v = b v u) (ha_pos : a.IsPosDefOn V) (hb_pos : b.IsPosDefOn V)
    (hψV : ∀ l, ψ l ∈ V) (heig : ∀ l, ∀ v ∈ V, a (ψ l) v = lam l * b (ψ l) v)
    (hortho : ∀ l m, b (ψ l) (ψ m) = if l = m then 1 else 0)
    (hComp : ∀ v ∈ V, (∀ i : Fin j, b (ψ i.castSucc) v = 0) → lam (Fin.last j) * b v v ≤ a v v)
    (hlam_pos : ∀ l, 0 < lam l) (hlam_mono : Monotone lam)
    (hne : (a.courantFischerSet b V_h j).Nonempty)
    (hQ_mem : ∀ v ∈ Submodule.span ℝ (Set.range ψ), Q v ∈ V_h)
    (hQ_err : ∀ v ∈ Submodule.span ℝ (Set.range ψ), a (v - Q v) (v - Q v) ≤ δ * a v v) :
    0 ≤ a.courantFischer b V_h j - lam (Fin.last j) ∧ 0 < a.courantFischer b V_h j ∧
      (a.courantFischer b V_h j - lam (Fin.last j)) / a.courantFischer b V_h j ≤ δ := by
  obtain ⟨P_a, hP⟩ := exists_isRitzProjOn_of_finite a V_h (ha_pos.mono hVh)
  have hEj_le : Submodule.span ℝ (Set.range ψ) ≤ V :=
    Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hψV l)
  exact knyazev_osborn_two_sided_bound_of_isRitzProjOn hVh ha_symm hb_symm ha_pos hb_pos hψV heig
    hortho hComp hlam_pos hlam_mono hne hP fun v hv ↦
      (apply_sub_ritzProj_le hP hVh ha_symm (ha_pos.mono hVh).isNonnegOn (hEj_le hv)
        (hQ_mem v hv)).trans (hQ_err v hv)

end KnyazevOsborn

section NormEquivalence

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a b : BilinForm ℝ X} {V_h V : Submodule ℝ X} {j : ℕ}
  {ψ : Fin (j + 1) → X} {lam : Fin (j + 1) → ℝ}

private lemma ritz_err_of_norm_equiv {E : Submodule ℝ X} {Q : X → X} {c₁ c₂ η : ℝ}
    (hVh : V_h ≤ V) (hEV : E ≤ V) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (ha_low : ∀ u ∈ V, c₁ * ‖u‖ ^ 2 ≤ a u u) (ha_high : ∀ u ∈ V, a u u ≤ c₂ * ‖u‖ ^ 2)
    (hQ_mem : ∀ v ∈ E, Q v ∈ V_h) (hη_nonneg : 0 ≤ η)
    (hQ_norm : ∀ v ∈ E, ‖v - Q v‖ ^ 2 ≤ η * ‖v‖ ^ 2) {v : X} (hv : v ∈ E) :
    a (v - Q v) (v - Q v) ≤ (c₂ / c₁) * η * a v v := by
  have hvV : v ∈ V := hEV hv
  have hnorm_v : ‖v‖ ^ 2 ≤ a v v / c₁ := (le_div_iff₀' hc₁).mpr (ha_low v hvV)
  calc a (v - Q v) (v - Q v)
      ≤ c₂ * ‖v - Q v‖ ^ 2 := ha_high (v - Q v) (V.sub_mem hvV (hVh (hQ_mem v hv)))
    _ ≤ c₂ * (η * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left (hQ_norm v hv) hc₂
    _ ≤ c₂ * (η * (a v v / c₁)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm_v hη_nonneg) hc₂
    _ = (c₂ / c₁) * η * a v v := by ring

/-- **Norm-Equivalence Knyazev–Osborn Relative Eigenvalue Bound**: if `a` satisfies the two-sided
quadratic norm equivalence `c₁ * ‖u‖ ^ 2 ≤ a u u ≤ c₂ * ‖u‖ ^ 2` (`0 < c₁`, `0 ≤ c₂`) on `V` and a
map `Q : X → X` into a finite-dimensional subspace `V_h ≤ V` satisfies `‖v - Q v‖ ^ 2 ≤ η * ‖v‖ ^ 2`
(`0 ≤ η`) on `Submodule.span ℝ (Set.range ψ)`, then
`(a.courantFischer b V_h j - lam (Fin.last j)) / a.courantFischer b V_h j ≤ (c₂ / c₁) * η`. -/
theorem knyazev_osborn_relative_eigenvalue_bound_of_norm_equiv [Module.Finite ℝ V_h]
    {Q : X → X} {c₁ c₂ η : ℝ} (hVh : V_h ≤ V)
    (ha_symm : ∀ u ∈ V, ∀ v ∈ V, a u v = a v u) (hb_symm : ∀ u ∈ V, ∀ v ∈ V, b u v = b v u)
    (hb_pos : b.IsPosDefOn V) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (ha_low : ∀ u ∈ V, c₁ * ‖u‖ ^ 2 ≤ a u u) (ha_high : ∀ u ∈ V, a u u ≤ c₂ * ‖u‖ ^ 2)
    (hψV : ∀ l, ψ l ∈ V) (heig : ∀ l, ∀ v ∈ V, a (ψ l) v = lam l * b (ψ l) v)
    (hortho : ∀ l m, b (ψ l) (ψ m) = if l = m then 1 else 0)
    (hlam_pos : ∀ l, 0 < lam l) (hlam_mono : Monotone lam)
    (hne : (a.courantFischerSet b V_h j).Nonempty)
    (hQ_mem : ∀ v ∈ Submodule.span ℝ (Set.range ψ), Q v ∈ V_h) (hη_nonneg : 0 ≤ η)
    (hQ_norm : ∀ v ∈ Submodule.span ℝ (Set.range ψ), ‖v - Q v‖ ^ 2 ≤ η * ‖v‖ ^ 2) :
    0 < a.courantFischer b V_h j ∧
      (a.courantFischer b V_h j - lam (Fin.last j)) / a.courantFischer b V_h j ≤
        (c₂ / c₁) * η :=
  knyazev_osborn_relative_eigenvalue_bound_of_map hVh ha_symm hb_symm
    (fun u hu hune ↦ lt_of_lt_of_le (mul_pos hc₁ (sq_pos_of_pos (norm_pos_iff.mpr hune)))
      (ha_low u hu))
    hb_pos hψV heig hortho hlam_pos hlam_mono hne hQ_mem fun _ hv ↦
      ritz_err_of_norm_equiv hVh (Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hψV l))
        hc₁ hc₂ ha_low ha_high hQ_mem hη_nonneg hQ_norm hv

/-- **Two-Sided Norm-Equivalence Knyazev–Osborn Bound** including `0 ≤ Λ_j - lam (Fin.last j)`. -/
theorem knyazev_osborn_two_sided_bound_of_norm_equiv [Module.Finite ℝ V_h]
    {Q : X → X} {c₁ c₂ η : ℝ} (hVh : V_h ≤ V)
    (ha_symm : ∀ u ∈ V, ∀ v ∈ V, a u v = a v u) (hb_symm : ∀ u ∈ V, ∀ v ∈ V, b u v = b v u)
    (hb_pos : b.IsPosDefOn V) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (ha_low : ∀ u ∈ V, c₁ * ‖u‖ ^ 2 ≤ a u u) (ha_high : ∀ u ∈ V, a u u ≤ c₂ * ‖u‖ ^ 2)
    (hψV : ∀ l, ψ l ∈ V) (heig : ∀ l, ∀ v ∈ V, a (ψ l) v = lam l * b (ψ l) v)
    (hortho : ∀ l m, b (ψ l) (ψ m) = if l = m then 1 else 0)
    (hComp : ∀ v ∈ V, (∀ i : Fin j, b (ψ i.castSucc) v = 0) → lam (Fin.last j) * b v v ≤ a v v)
    (hlam_pos : ∀ l, 0 < lam l) (hlam_mono : Monotone lam)
    (hne : (a.courantFischerSet b V_h j).Nonempty)
    (hQ_mem : ∀ v ∈ Submodule.span ℝ (Set.range ψ), Q v ∈ V_h) (hη_nonneg : 0 ≤ η)
    (hQ_norm : ∀ v ∈ Submodule.span ℝ (Set.range ψ), ‖v - Q v‖ ^ 2 ≤ η * ‖v‖ ^ 2) :
    0 ≤ a.courantFischer b V_h j - lam (Fin.last j) ∧ 0 < a.courantFischer b V_h j ∧
      (a.courantFischer b V_h j - lam (Fin.last j)) / a.courantFischer b V_h j ≤
        (c₂ / c₁) * η :=
  knyazev_osborn_two_sided_bound_of_map hVh ha_symm hb_symm
    (fun u hu hune ↦ lt_of_lt_of_le (mul_pos hc₁ (sq_pos_of_pos (norm_pos_iff.mpr hune)))
      (ha_low u hu))
    hb_pos hψV heig hortho hComp hlam_pos hlam_mono hne hQ_mem fun _ hv ↦
      ritz_err_of_norm_equiv hVh (Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hψV l))
        hc₁ hc₂ ha_low ha_high hQ_mem hη_nonneg hQ_norm hv

end NormEquivalence

/-! ### Concrete `Fin 2 → ℝ` and `Fin 3 → ℝ` Non-Vacuity and Cluster-Robustness Witnesses -/

section ConcreteWitnesses

private lemma isPosDefOn_diag_fin2 {d₀ d₁ : ℝ} (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) :
    (diagBilinForm ![d₀, d₁]).IsPosDefOn ⊤ := fun x _ hxne ↦ by
  simp only [diagBilinForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hxne (funext fun i ↦ by fin_cases i <;> assumption)
    rw [h0, mul_zero, zero_add, mul_assoc]; exact mul_pos hd₁ (mul_self_pos.mpr h1)
  · rw [mul_assoc, mul_assoc]
    exact add_pos_of_pos_of_nonneg (mul_pos hd₀ (mul_self_pos.mpr h0))
      (mul_nonneg hd₁.le (mul_self_nonneg (x 1)))

/-- Positive `[Nontrivial]` non-vacuity witness for `IsRitzProjOn` on `Fin 2 → ℝ`: coordinate
projection onto the first axis is the `(diagBilinForm ![1, 2])`-Ritz projection onto the span of
`Pi.single 0 1`. -/
theorem exists_isRitzProjOn_fin2 :
    ∃ (a : BilinForm ℝ (Fin 2 → ℝ)) (V_h : Submodule ℝ (Fin 2 → ℝ))
      (P_a : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      a.IsPosDefOn ⊤ ∧ V_h ≠ ⊥ ∧ V_h ≠ ⊤ ∧ a.IsRitzProjOn V_h P_a := by
  let a := diagBilinForm ![1, 2]; let e₀ : Fin 2 → ℝ := Pi.single 0 1
  let V_h : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {e₀}
  let P_a : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ v 0 • e₀, map_add' := fun _ _ ↦ by simp [add_smul],
      map_smul' := fun _ _ ↦ by simp [mul_smul] }
  refine ⟨a, V_h, P_a, isPosDefOn_diag_fin2 one_pos two_pos,
    fun hbot ↦ by
      have he₀ : e₀ ∈ V_h := Submodule.mem_span_singleton_self e₀
      rw [hbot, Submodule.mem_bot] at he₀; have := congrFun he₀ 0; simp [e₀] at this,
    fun htop ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (htop.symm ▸ Submodule.mem_top : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) ∈ V_h)
      have := congrFun hc 1; simp [e₀] at this,
    fun v ↦ ⟨Submodule.mem_span_singleton.mpr ⟨v 0, rfl⟩, fun w hw ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw; simp [a, P_a, e₀]⟩⟩

/-- Negative `[Nontrivial]` non-tautology witness for `IsRitzProjOn` on `Fin 2 → ℝ`: an oblique
projection onto `Submodule.span ℝ {Pi.single 0 1}` fails to be `(diagBilinForm ![1, 1])`-orthogonal.
-/
theorem exists_not_isRitzProjOn_fin2 :
    ∃ (a : BilinForm ℝ (Fin 2 → ℝ)) (V_h : Submodule ℝ (Fin 2 → ℝ))
      (Q : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      a.IsPosDefOn ⊤ ∧ (∀ v, Q v ∈ V_h) ∧ (∀ w ∈ V_h, Q w = w) ∧ ¬ a.IsRitzProjOn V_h Q := by
  let a := diagBilinForm ![1, 1]; let e₀ : Fin 2 → ℝ := Pi.single 0 1
  let V_h : Submodule ℝ (Fin 2 → ℝ) := Submodule.span ℝ {e₀}
  let Q : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ (v 0 + v 1) • e₀, map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; module,
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  refine ⟨a, V_h, Q, isPosDefOn_diag_fin2 one_pos one_pos,
    fun v ↦ Submodule.mem_span_singleton.mpr ⟨v 0 + v 1, rfl⟩,
    fun w hw ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw; ext i; fin_cases i <;> simp [Q, e₀],
    fun hRitz ↦ by
      have hortho := (hRitz (Pi.single 1 1)).2 e₀ (Submodule.mem_span_singleton_self e₀)
      simp [a, Q, e₀] at hortho⟩

/-- Diagonal bilinear form `(x, y) ↦ ∑ i : Fin 3, d i * x i * y i` on `Fin 3 → ℝ`. -/
def diagBilinFormFin3 (d : Fin 3 → ℝ) : BilinForm ℝ (Fin 3 → ℝ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ ∑ i : Fin 3, d i * x i * y i)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, Fin.sum_univ_three]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply, Fin.sum_univ_three]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring)

lemma diagBilinFormFin3_def (d : Fin 3 → ℝ) :
    diagBilinFormFin3 d =
      LinearMap.mk₂ ℝ (fun x y ↦ ∑ i : Fin 3, d i * x i * y i)
        (fun _ _ _ ↦ by simp only [Pi.add_apply, Fin.sum_univ_three]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring)
        (fun _ _ _ ↦ by simp only [Pi.add_apply, Fin.sum_univ_three]; ring)
        (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring) := rfl

@[simp, grind =]
lemma diagBilinFormFin3_apply (d x y : Fin 3 → ℝ) :
    diagBilinFormFin3 d x y = d 0 * x 0 * y 0 + d 1 * x 1 * y 1 + d 2 * x 2 * y 2 := by
  simp only [diagBilinFormFin3, LinearMap.mk₂_apply, Fin.sum_univ_three]

/-- Clustered-eigenvalue witness on `Fin 3 → ℝ` (`(1, 1 + ε, 10)` as `ε → 0⁺`): for any `0 < ε ≤ 1`
and subspace tilt `θ : ℝ` of the `2`-dimensional Ritz subspace `V_h = span {e₀, e₁ + θ e₂}`, the
Knyazev–Osborn theorem bounds the second Ritz eigenvalue `Λ_1` by `0 ≤ Λ_1 - (1 + ε)` and
`(Λ_1 - (1 + ε)) / Λ_1 ≤ 10 * θ ^ 2`, uniformly independent of the vanishing cluster gap `ε`. -/
theorem witness_cluster_robust_fin3 {ε θ : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let a := diagBilinFormFin3 ![1, 1 + ε, 10]
    let b := diagBilinFormFin3 ![1, 1, 1]
    let g₀ : Fin 3 → ℝ := ![1, 0, 0]; let g₁ : Fin 3 → ℝ := ![0, 1, θ]
    let V_h : Submodule ℝ (Fin 3 → ℝ) := Submodule.span ℝ (Set.range ![g₀, g₁])
    0 ≤ a.courantFischer b V_h 1 - (1 + ε) ∧ 0 < a.courantFischer b V_h 1 ∧
      (a.courantFischer b V_h 1 - (1 + ε)) / a.courantFischer b V_h 1 ≤ 10 * θ ^ 2 := by
  intro a b g₀ g₁ V_h
  let ψ : Fin 2 → (Fin 3 → ℝ) := fun l ↦ if l = 0 then ![1, 0, 0] else ![0, 1, 0]
  let lam : Fin 2 → ℝ := ![1, 1 + ε]
  let Q : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun v ↦ v 0 • g₀ + v 1 • g₁
  have hb_pos : b.IsPosDefOn ⊤ := fun x _ hxne ↦ by
    simp only [b, diagBilinFormFin3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul]
    by_contra hle; push Not at hle
    exact hxne (funext fun i ↦ by
      fin_cases i <;> dsimp <;> exact mul_self_eq_zero.mp
        (by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]))
  have ha_pos : a.IsPosDefOn ⊤ := fun x hx hxne ↦ by
    have hbx := hb_pos x hx hxne
    simp only [a, b, diagBilinFormFin3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul] at hbx ⊢
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hli_g : LinearIndependent ℝ ![g₀, g₁] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    simp [Fin.sum_univ_two, g₀, g₁] at h0 h1; fin_cases i <;> assumption
  have hFinVh : Module.Finite ℝ V_h := Module.Finite.span_of_finite ℝ (Set.finite_range ![g₀, g₁])
  have hDimVh : Module.finrank ℝ V_h = 2 := by rw [finrank_span_eq_card hli_g, Fintype.card_fin]
  have hlam1 : lam (Fin.last 1) = 1 + ε := rfl
  have hComp : ∀ v ∈ (⊤ : Submodule ℝ (Fin 3 → ℝ)),
      (∀ i : Fin 1, b (ψ i.castSucc) v = 0) → lam (Fin.last 1) * b v v ≤ a v v := fun v _ hv ↦ by
    have hv0 : v 0 = 0 := by simpa [b, ψ] using hv 0
    rw [hlam1]; simp only [a, b, diagBilinFormFin3_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hv0, mul_zero,
      zero_add, one_mul]
    nlinarith [hε_le, sq_nonneg (v 1), sq_nonneg (v 2)]
  have hlam_pos : ∀ l : Fin 2, 0 < lam l := fun l ↦ by
    fin_cases l
    · simp [lam]
    · simp [lam]; linarith
  have hlam_mono : Monotone lam := fun l m hlm ↦ by
    fin_cases l <;> fin_cases m
    · exact le_rfl
    · simp [lam]; linarith
    · simp at hlm
    · exact le_rfl
  have hQ_mem : ∀ v ∈ Submodule.span ℝ (Set.range ψ), Q v ∈ V_h := fun v _ ↦
    V_h.add_mem (V_h.smul_mem (v 0) (Submodule.subset_span ⟨0, rfl⟩))
      (V_h.smul_mem (v 1) (Submodule.subset_span ⟨1, rfl⟩))
  have hQ_err : ∀ v ∈ Submodule.span ℝ (Set.range ψ),
      a (v - Q v) (v - Q v) ≤ (10 * θ ^ 2) * a v v := fun v hv ↦ by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
    have hv2 : (∑ i : Fin 2, c i • ψ i) 2 = 0 := by simp [Fin.sum_univ_two, ψ]
    set u := ∑ i : Fin 2, c i • ψ i
    have hlhs : a (u - Q u) (u - Q u) = 10 * θ ^ 2 * (u 1) ^ 2 := by
      have h0 : (u - Q u) 0 = 0 := by simp [Q, g₀, g₁]
      have h1 : (u - Q u) 1 = 0 := by simp [Q, g₀, g₁]
      have h2 : (u - Q u) 2 = -(u 1 * θ) := by simp [Q, g₀, g₁, hv2]
      simp only [a, diagBilinFormFin3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, h0, h1, h2]; ring
    have hu_le : (u 1) ^ 2 ≤ a u u := by
      simp only [a, diagBilinFormFin3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hv2]
      nlinarith [sq_nonneg (u 0), mul_nonneg hε_pos.le (sq_nonneg (u 1))]
    rw [hlhs]
    have h10θ : 0 ≤ 10 * θ ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left hu_le h10θ
  have hres := @knyazev_osborn_two_sided_bound_of_map _ _ _ a b V_h ⊤ 1 ψ lam hFinVh Q (10 * θ ^ 2)
    le_top (fun _ _ _ _ ↦ by simp [a]; ring) (fun _ _ _ _ ↦ by simp [b]; ring) ha_pos hb_pos
    (fun _ ↦ Submodule.mem_top) (fun l _ _ ↦ by fin_cases l <;> simp [a, b, ψ, lam])
    (fun l m ↦ by fin_cases l <;> fin_cases m <;> simp [b, ψ]) hComp hlam_pos hlam_mono
    ⟨_, V_h, ⟨le_rfl, hFinVh, hDimVh⟩, rfl⟩ hQ_mem hQ_err
  rwa [hlam1] at hres

end ConcreteWitnesses

end LinearMap.BilinForm

end
