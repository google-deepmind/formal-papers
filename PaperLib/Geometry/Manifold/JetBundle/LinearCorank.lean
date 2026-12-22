module

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic

import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Linear Corank Strata and Schur-Complement Slice Charts

For finite-dimensional real normed spaces `E` and `F` of dimensions `n` and `ℓ`, the **corank** of
a continuous linear map `L : E →L[ℝ] F` is the defect `min n ℓ - rank L`. For each
`k ≤ min n ℓ`, the **corank-`k` stratum** `Manifold.linearCorankStratum E F k` consists of all
linear maps of corank `k`, i.e., of exact rank `min n ℓ - k`.

Using block decompositions adapted to `ker L₀` and `range L₀` together with the real-analytic
Schur-complement map `((A, B, C), D) ↦ ((A, B, C), D - C ∘ A⁻¹ ∘ B)` on the open locus where the
top-left block `A` is invertible, this module proves:

1. **Corank and codimension arithmetic**: `Manifold.corankCodim`, `Manifold.linearCorank`,
   invariance of `linearCorank` under pre- and post-composition by continuous linear equivalences,
   and characterizations in terms of rank and nullity.
2. **Schur-complement slice chart theorem**: `Manifold.isEmbeddedSubmanifold_linearCorankStratum`,
   showing that for every regularity `r : ℕ∞ω` (including `r = ω`) and every `k ≤ min n ℓ`,
   `linearCorankStratum E F k` is a `C^r` embedded submanifold of `E →L[ℝ] F` of dimension
   `n * ℓ - corankCodim n ℓ k`.
3. **Intrinsic tangent space characterization**:
   `Manifold.submanifoldTangentSubspace_linearCorankStratum`, showing that at every
   `L₀ ∈ linearCorankStratum E F k`, the tangent space consists of all `H : E →L[ℝ] F` mapping
   `ker L₀` into `range L₀`.
4. **Nontrivial witnesses**: positive and negative membership witnesses on
   `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)`.

## Main declarations

- `Manifold.corankCodim`, `Manifold.corankCodim_def`, `Manifold.corankCodim_symm`,
  `Manifold.corankCodim_zero`, `Manifold.corankCodim_eq_mul_sub`,
  `Manifold.corankCodim_le_mul`, `Manifold.corankCodim_one_right`,
  `Manifold.corankCodim_one_of_le`.
- `Manifold.linearCorank`, `Manifold.linearCorank_def`,
  `Manifold.linearCorank_comp_equiv_right`, `Manifold.linearCorank_equiv_left_comp`,
  `Manifold.linearCorank_equiv_comp_equiv`, `Manifold.linearCorank_eq_iff`,
  `Manifold.linearCorank_eq_finrank_ker`, `Manifold.linearCorank_eq_one_real_iff`.
- `Manifold.linearCorankStratum`, `Manifold.linearCorankStratum_def`,
  `Manifold.mem_linearCorankStratum_iff`.
- `Manifold.isEmbeddedSubmanifold_linearCorankStratum`,
  `Manifold.submanifoldTangentSubspace_linearCorankStratum`.
- `Manifold.exists_mem_linearCorankStratum_finTwo_one`,
  `Manifold.id_notMem_linearCorankStratum_finTwo_one`,
  `Manifold.zero_notMem_linearCorankStratum_finTwo_one`.
-/

public section

open Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Corank codimension arithmetic -/

section CorankCodim

/-- The codimension of the corank-`k` determinantal stratum in `Hom(ℝⁿ, ℝ^ℓ)`, given by
`(n - min n ℓ + k) * (ℓ - min n ℓ + k)`. -/
def corankCodim (n ℓ k : ℕ) : ℕ :=
  (n - min n ℓ + k) * (ℓ - min n ℓ + k)

/-- Defining formula for `Manifold.corankCodim`. -/
theorem corankCodim_def (n ℓ k : ℕ) :
    corankCodim n ℓ k = (n - min n ℓ + k) * (ℓ - min n ℓ + k) := by
  rfl

/-- `Manifold.corankCodim` is symmetric in the source and target dimensions. -/
theorem corankCodim_symm (n ℓ k : ℕ) : corankCodim n ℓ k = corankCodim ℓ n k := by
  simp only [corankCodim_def, min_comm n ℓ, mul_comm]

/-- The maximal-rank (`k = 0`) stratum has codimension `0`. -/
@[simp]
theorem corankCodim_zero (n ℓ : ℕ) : corankCodim n ℓ 0 = 0 := by
  rw [corankCodim_def]
  rcases le_total n ℓ with h | h
  · simp [min_eq_left h]
  · simp [min_eq_right h]

/-- When `n ≤ ℓ`, `corankCodim n ℓ k = k * (ℓ - n + k)`. -/
theorem corankCodim_of_le {n ℓ : ℕ} (h : n ≤ ℓ) (k : ℕ) :
    corankCodim n ℓ k = k * (ℓ - n + k) := by
  simp [corankCodim_def, min_eq_left h]

/-- When `ℓ ≤ n`, `corankCodim n ℓ k = (n - ℓ + k) * k`. -/
theorem corankCodim_of_ge {n ℓ : ℕ} (h : ℓ ≤ n) (k : ℕ) :
    corankCodim n ℓ k = (n - ℓ + k) * k := by
  simp [corankCodim_def, min_eq_right h]

/-- For equal source and target dimensions, `corankCodim n n k = k * k`. -/
@[simp]
theorem corankCodim_self (n k : ℕ) : corankCodim n n k = k * k := by
  simp [corankCodim_def]

/-- For `k ≤ min n ℓ`, `corankCodim n ℓ k` equals `(n - m) * (ℓ - m)` where `m = min n ℓ - k` is
the exact rank of maps in the stratum. -/
theorem corankCodim_eq_mul_sub {n ℓ k : ℕ} (hk : k ≤ min n ℓ) :
    corankCodim n ℓ k = (n - (min n ℓ - k)) * (ℓ - (min n ℓ - k)) := by
  rw [corankCodim_def]
  have hn : min n ℓ ≤ n := min_le_left n ℓ
  have hℓ : min n ℓ ≤ ℓ := min_le_right n ℓ
  congr 1 <;> omega

/-- For `k ≤ min n ℓ`, `corankCodim n ℓ k` does not exceed the ambient dimension `n * ℓ`. -/
theorem corankCodim_le_mul {n ℓ k : ℕ} (hk : k ≤ min n ℓ) :
    corankCodim n ℓ k ≤ n * ℓ := by
  rw [corankCodim_eq_mul_sub hk]
  exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)

/-- For scalar-valued linear functionals on an `n`-dimensional space (`1 ≤ n`), the corank-`1`
stratum (`{0}`) has codimension `n`. -/
theorem corankCodim_one_right {n : ℕ} (hn : 1 ≤ n) : corankCodim n 1 1 = n := by
  rw [corankCodim_of_ge hn]
  omega

/-- For `n ≤ ℓ`, the corank-`1` stratum has codimension `ℓ - n + 1`. -/
theorem corankCodim_one_of_le {n ℓ : ℕ} (h : n ≤ ℓ) : corankCodim n ℓ 1 = ℓ - n + 1 := by
  rw [corankCodim_of_le h, one_mul]

end CorankCodim

/-! ### Linear corank and invariance -/

section LinearCorank

variable {E E' F F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The corank of a continuous linear map `L : E →L[ℝ] F`, defined as
`min (finrank ℝ E) (finrank ℝ F) - finrank ℝ (range L)`. -/
noncomputable def linearCorank (L : E →L[ℝ] F) : ℕ :=
  min (Module.finrank ℝ E) (Module.finrank ℝ F) - Module.finrank ℝ (LinearMap.range L.toLinearMap)

/-- Defining formula for `Manifold.linearCorank`. -/
theorem linearCorank_def (L : E →L[ℝ] F) :
    linearCorank L =
      min (Module.finrank ℝ E) (Module.finrank ℝ F) -
        Module.finrank ℝ (LinearMap.range L.toLinearMap) := by
  rfl

/-- The linear corank is bounded above by `min (finrank ℝ E) (finrank ℝ F)`. -/
theorem linearCorank_le_min (L : E →L[ℝ] F) :
    linearCorank L ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F) :=
  Nat.sub_le _ _

/-- The zero continuous linear map has maximal corank `min (finrank ℝ E) (finrank ℝ F)`. -/
@[simp]
theorem linearCorank_zero :
    linearCorank (0 : E →L[ℝ] F) = min (Module.finrank ℝ E) (Module.finrank ℝ F) := by
  rw [linearCorank_def,
    show LinearMap.range (0 : E →L[ℝ] F).toLinearMap = ⊥ from LinearMap.range_eq_bot.2 rfl]
  simp

/-- `Manifold.linearCorank` is invariant under pre-composition by a continuous linear
equivalence. -/
theorem linearCorank_comp_equiv_right (L : E →L[ℝ] F) (e : E' ≃L[ℝ] E) :
    linearCorank (L.comp (e : E' →L[ℝ] E)) = linearCorank L := by
  rw [linearCorank_def, linearCorank_def, e.toLinearEquiv.finrank_eq]
  congr 1
  have hrange :
      LinearMap.range (L.comp (e : E' →L[ℝ] E)).toLinearMap = LinearMap.range L.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨e.symm x, by simpa using hx⟩⟩
  rw [hrange]

/-- `Manifold.linearCorank` is invariant under post-composition by a continuous linear
equivalence. -/
theorem linearCorank_equiv_left_comp (e : F ≃L[ℝ] F') (L : E →L[ℝ] F) :
    linearCorank ((e : F →L[ℝ] F').comp L) = linearCorank L := by
  rw [linearCorank_def, linearCorank_def, ← e.toLinearEquiv.finrank_eq]
  congr 1
  have hrange :
      LinearMap.range ((e : F →L[ℝ] F').comp L).toLinearMap =
        Submodule.map e.toLinearEquiv.toLinearMap (LinearMap.range L.toLinearMap) := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      Submodule.mem_map]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨L x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hy⟩ ↦ ⟨x, hy⟩⟩
  rw [hrange, (e.toLinearEquiv.submoduleMap (LinearMap.range L.toLinearMap)).finrank_eq]

/-- `Manifold.linearCorank` is invariant under simultaneous pre- and post-composition by continuous
linear equivalences. -/
theorem linearCorank_equiv_comp_equiv (eF : F ≃L[ℝ] F') (L : E →L[ℝ] F) (eE : E' ≃L[ℝ] E) :
    linearCorank (((eF : F →L[ℝ] F').comp L).comp (eE : E' →L[ℝ] E)) = linearCorank L := by
  rw [linearCorank_comp_equiv_right, linearCorank_equiv_left_comp]

/-- In finite dimensions, the rank of a continuous linear map is at most
`min (finrank ℝ E) (finrank ℝ F)`. -/
theorem finrank_range_le_min [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (L : E →L[ℝ] F) :
    Module.finrank ℝ (LinearMap.range L.toLinearMap) ≤
      min (Module.finrank ℝ E) (Module.finrank ℝ F) :=
  le_min (LinearMap.finrank_range_le L.toLinearMap)
    (Submodule.finrank_le (LinearMap.range L.toLinearMap))

/-- For finite-dimensional `E` and `F` and `k ≤ min (finrank ℝ E) (finrank ℝ F)`, `L` has corank
`k` if and only if its range has dimension `min (finrank ℝ E) (finrank ℝ F) - k`. -/
theorem linearCorank_eq_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (L : E →L[ℝ] F)
    {k : ℕ} (hk : k ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F)) :
    linearCorank L = k ↔
      Module.finrank ℝ (LinearMap.range L.toLinearMap) =
        min (Module.finrank ℝ E) (Module.finrank ℝ F) - k := by
  have hle := finrank_range_le_min L
  rw [linearCorank_def]
  omega

/-- When `finrank ℝ E ≤ finrank ℝ F` and `E` is finite-dimensional, the linear corank of `L` equals
its nullity `finrank ℝ (ker L)`. -/
theorem linearCorank_eq_finrank_ker [FiniteDimensional ℝ E] (L : E →L[ℝ] F)
    (hle : Module.finrank ℝ E ≤ Module.finrank ℝ F) :
    linearCorank L = Module.finrank ℝ (LinearMap.ker L.toLinearMap) := by
  rw [linearCorank_def, min_eq_left hle]
  have hrn := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  omega

/-- On a nontrivial finite-dimensional real normed space, a continuous linear functional has
corank `1` if and only if it is zero. -/
theorem linearCorank_eq_one_real_iff [FiniteDimensional ℝ E] [Nontrivial E] (L : E →L[ℝ] ℝ) :
    linearCorank L = 1 ↔ L = 0 := by
  have hpos : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hmin : min (Module.finrank ℝ E) (Module.finrank ℝ ℝ) = 1 := by
    rw [Module.finrank_self, min_eq_right hpos]
  rw [linearCorank_eq_iff L (by omega), hmin]
  simp only [Nat.sub_self, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  exact ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ by
      simpa using LinearMap.congr_fun h v,
    fun h ↦ by simp [h]⟩

end LinearCorank

section LinearCorankStratum

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The corank-`k` determinantal stratum in `E →L[ℝ] F`, consisting of all continuous linear maps
of linear corank `k`. -/
def linearCorankStratum (k : ℕ) : Set (E →L[ℝ] F) :=
  {L | linearCorank L = k}

/-- Defining formula for `Manifold.linearCorankStratum`. -/
theorem linearCorankStratum_def (k : ℕ) :
    linearCorankStratum E F k = {L | linearCorank L = k} := by
  rfl

variable {E F}

/-- Membership characterization for `Manifold.linearCorankStratum`. -/
@[simp]
theorem mem_linearCorankStratum_iff {L : E →L[ℝ] F} {k : ℕ} :
    L ∈ linearCorankStratum E F k ↔ linearCorank L = k := by
  rfl

end LinearCorankStratum

/-! ### Block decompositions and Schur-complement slice charts -/

section SchurComplement

private theorem exists_block_splitting {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L₀ : E →L[ℝ] F) {m : ℕ} (hm : Module.finrank ℝ (LinearMap.range L₀.toLinearMap) = m) :
    let p := Module.finrank ℝ E - m
    let q := Module.finrank ℝ F - m
    ∃ (eE : E ≃L[ℝ] (Fin m → ℝ) × (Fin p → ℝ)) (eF : F ≃L[ℝ] (Fin m → ℝ) × (Fin q → ℝ)),
      (∀ v : E, v ∈ LinearMap.ker L₀.toLinearMap ↔ (eE v).1 = 0) ∧
      (∀ w : F, w ∈ LinearMap.range L₀.toLinearMap ↔ (eF w).2 = 0) ∧
      (∀ (u : Fin m → ℝ) (v : Fin p → ℝ), eF (L₀ (eE.symm (u, v))) = (u, 0)) := by
  intro p q
  let K := LinearMap.ker L₀.toLinearMap
  let R := LinearMap.range L₀.toLinearMap
  obtain ⟨E₁, hE_symm⟩ := Submodule.exists_isCompl K
  have hE : IsCompl E₁ K := hE_symm.symm
  obtain ⟨F₂, hF⟩ := Submodule.exists_isCompl R
  let φ₀ : E₁ →ₗ[ℝ] R :=
    (L₀.toLinearMap.domRestrict E₁).codRestrict R fun x ↦ ⟨x.val, rfl⟩
  have hφ₀_inj : Injective φ₀ := by
    intro x y hxy
    have hsub : x.val - y.val ∈ E₁ ⊓ K := by
      refine ⟨E₁.sub_mem x.property y.property, ?_⟩
      change L₀ (x.val - y.val) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    rw [hE.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hsub
    exact Subtype.ext hsub
  have hφ₀_surj : Surjective φ₀ := by
    rintro ⟨y, x, rfl⟩
    have hx : x ∈ E₁ ⊔ K := by rw [hE.sup_eq_top]; trivial
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 hx
    refine ⟨⟨x₁, hx₁⟩, Subtype.ext ?_⟩
    change L₀ x₁ = L₀ (x₁ + x₂)
    rw [map_add, show L₀ x₂ = 0 from hx₂, add_zero]
  let e₁ : E₁ ≃ₗ[ℝ] R := LinearEquiv.ofBijective φ₀ ⟨hφ₀_inj, hφ₀_surj⟩
  have hK_dim : Module.finrank ℝ K = p := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L₀.toLinearMap
    rw [hm] at hrn
    change m + Module.finrank ℝ K = Module.finrank ℝ E at hrn
    omega
  have hF₂_dim : Module.finrank ℝ F₂ = q := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hF
    rw [hm] at hsum
    omega
  let ψR : R ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofFinrankEq R (Fin m → ℝ) (by simp [R, hm])
  let ψK : K ≃ₗ[ℝ] (Fin p → ℝ) :=
    LinearEquiv.ofFinrankEq K (Fin p → ℝ) (by simp [hK_dim])
  let ψF₂ : F₂ ≃ₗ[ℝ] (Fin q → ℝ) :=
    LinearEquiv.ofFinrankEq F₂ (Fin q → ℝ) (by simp [hF₂_dim])
  let splitE : (E₁ × K) ≃ₗ[ℝ] E := Submodule.prodEquivOfIsCompl E₁ K hE
  let splitF : (R × F₂) ≃ₗ[ℝ] F := Submodule.prodEquivOfIsCompl R F₂ hF
  let eE : E ≃L[ℝ] (Fin m → ℝ) × (Fin p → ℝ) :=
    (splitE.symm.trans ((e₁.trans ψR).prodCongr ψK)).toContinuousLinearEquiv
  let eF : F ≃L[ℝ] (Fin m → ℝ) × (Fin q → ℝ) :=
    (splitF.symm.trans (ψR.prodCongr ψF₂)).toContinuousLinearEquiv
  refine ⟨eE, eF, ?_, ?_, ?_⟩
  · intro v
    have h1 : (eE v).1 = 0 ↔ (splitE.symm v).1 = 0 := by
      change ψR (e₁ (splitE.symm v).1) = 0 ↔ (splitE.symm v).1 = 0
      exact (e₁.trans ψR).map_eq_zero_iff
    rw [h1]
    constructor
    · intro hv
      have hpair : splitE (0, ⟨v, hv⟩) = v := by simp [splitE]
      have hsymm : splitE.symm v = (0, ⟨v, hv⟩) := splitE.symm_apply_eq.2 hpair.symm
      rw [hsymm]
    · intro h0
      have hv : v = ((splitE.symm v).1 : E) + ((splitE.symm v).2 : E) := by
        simpa [splitE] using (splitE.apply_symm_apply v).symm
      rw [hv, h0, Submodule.coe_zero, zero_add]
      exact (splitE.symm v).2.property
  · intro w
    have h2 : (eF w).2 = 0 ↔ (splitF.symm w).2 = 0 := by
      change ψF₂ (splitF.symm w).2 = 0 ↔ (splitF.symm w).2 = 0
      exact ψF₂.map_eq_zero_iff
    rw [h2]
    constructor
    · intro hw
      have hpair : splitF (⟨w, hw⟩, 0) = w := by simp [splitF]
      have hsymm : splitF.symm w = (⟨w, hw⟩, 0) := splitF.symm_apply_eq.2 hpair.symm
      rw [hsymm]
    · intro h0
      have hw : w = ((splitF.symm w).1 : F) + ((splitF.symm w).2 : F) := by
        simpa [splitF] using (splitF.apply_symm_apply w).symm
      rw [hw, h0, Submodule.coe_zero, add_zero]
      exact (splitF.symm w).1.property
  · intro u v
    have hsymmE : eE.symm (u, v) = (e₁.symm (ψR.symm u) : E) + (ψK.symm v : E) := rfl
    have hL₀ : L₀ (eE.symm (u, v)) = (ψR.symm u : F) := by
      rw [hsymmE, map_add, show L₀ (ψK.symm v : E) = 0 from (ψK.symm v).property, add_zero]
      exact congrArg Subtype.val (e₁.apply_symm_apply (ψR.symm u))
    rw [hL₀]
    have hpair : splitF (ψR.symm u, 0) = (ψR.symm u : F) := by simp [splitF]
    have hsymm : splitF.symm (ψR.symm u : F) = (ψR.symm u, 0) := splitF.symm_apply_eq.2 hpair.symm
    change (ψR (splitF.symm (ψR.symm u : F)).1, ψF₂ (splitF.symm (ψR.symm u : F)).2) = (u, 0)
    rw [hsymm]
    simp

private def blockEquiv (E₁ E₂ F₁ F₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] :
    ((E₁ × E₂) →L[ℝ] (F₁ × F₂)) ≃L[ℝ]
      (((E₁ →L[ℝ] F₁) × (E₂ →L[ℝ] F₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) :=
  { toFun := fun M ↦
      ((((ContinuousLinearMap.fst ℝ F₁ F₂).comp M).comp (ContinuousLinearMap.inl ℝ E₁ E₂),
        ((ContinuousLinearMap.fst ℝ F₁ F₂).comp M).comp (ContinuousLinearMap.inr ℝ E₁ E₂),
        ((ContinuousLinearMap.snd ℝ F₁ F₂).comp M).comp (ContinuousLinearMap.inl ℝ E₁ E₂)),
        ((ContinuousLinearMap.snd ℝ F₁ F₂).comp M).comp (ContinuousLinearMap.inr ℝ E₁ E₂))
    invFun := fun P ↦
      (P.1.1.comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
          P.1.2.1.comp (ContinuousLinearMap.snd ℝ E₁ E₂)).prod
        (P.1.2.2.comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
          P.2.comp (ContinuousLinearMap.snd ℝ E₁ E₂))
    left_inv := fun M ↦ by
      apply ContinuousLinearMap.ext
      rintro ⟨x, y⟩
      apply Prod.ext
      · change (M (x, 0)).1 + (M (0, y)).1 = (M (x, y)).1
        rw [← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
      · change (M (x, 0)).2 + (M (0, y)).2 = (M (x, y)).2
        rw [← Prod.snd_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    right_inv := fun ⟨⟨A, B, C⟩, D⟩ ↦ by
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;>
        (apply ContinuousLinearMap.ext; intro x; simp)
    map_add' := fun M₁ M₂ ↦ by
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;>
        (apply ContinuousLinearMap.ext; intro x; simp)
    map_smul' := fun c M ↦ by
      refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;>
        (apply ContinuousLinearMap.ext; intro x; simp)
    continuous_toFun := by
      have h1 : Continuous (fun M : (E₁ × E₂) →L[ℝ] (F₁ × F₂) ↦
          ((ContinuousLinearMap.fst ℝ F₁ F₂).comp M).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) :=
        ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) F₁).flip
          (ContinuousLinearMap.inl ℝ E₁ E₂)).continuous.comp
          ((ContinuousLinearMap.compL ℝ (E₁ × E₂) (F₁ × F₂) F₁
            (ContinuousLinearMap.fst ℝ F₁ F₂)).continuous)
      have h2 : Continuous (fun M : (E₁ × E₂) →L[ℝ] (F₁ × F₂) ↦
          ((ContinuousLinearMap.fst ℝ F₁ F₂).comp M).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) :=
        ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) F₁).flip
          (ContinuousLinearMap.inr ℝ E₁ E₂)).continuous.comp
          ((ContinuousLinearMap.compL ℝ (E₁ × E₂) (F₁ × F₂) F₁
            (ContinuousLinearMap.fst ℝ F₁ F₂)).continuous)
      have h3 : Continuous (fun M : (E₁ × E₂) →L[ℝ] (F₁ × F₂) ↦
          ((ContinuousLinearMap.snd ℝ F₁ F₂).comp M).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) :=
        ((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) F₂).flip
          (ContinuousLinearMap.inl ℝ E₁ E₂)).continuous.comp
          ((ContinuousLinearMap.compL ℝ (E₁ × E₂) (F₁ × F₂) F₂
            (ContinuousLinearMap.snd ℝ F₁ F₂)).continuous)
      have h4 : Continuous (fun M : (E₁ × E₂) →L[ℝ] (F₁ × F₂) ↦
          ((ContinuousLinearMap.snd ℝ F₁ F₂).comp M).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) :=
        ((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) F₂).flip
          (ContinuousLinearMap.inr ℝ E₁ E₂)).continuous.comp
          ((ContinuousLinearMap.compL ℝ (E₁ × E₂) (F₁ × F₂) F₂
            (ContinuousLinearMap.snd ℝ F₁ F₂)).continuous)
      exact (h1.prodMk (h2.prodMk h3)).prodMk h4
    continuous_invFun := by
      have hf1 : Continuous (fun P :
          (((E₁ →L[ℝ] F₁) × (E₂ →L[ℝ] F₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) ↦
          P.1.1.comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
            P.1.2.1.comp (ContinuousLinearMap.snd ℝ E₁ E₂)) :=
        (((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₁ F₁).flip
            (ContinuousLinearMap.fst ℝ E₁ E₂)).continuous.comp
            (continuous_fst.comp continuous_fst)).add
          (((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₂ F₁).flip
            (ContinuousLinearMap.snd ℝ E₁ E₂)).continuous.comp
            (continuous_fst.comp (continuous_snd.comp continuous_fst)))
      have hf2 : Continuous (fun P :
          (((E₁ →L[ℝ] F₁) × (E₂ →L[ℝ] F₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) ↦
          P.1.2.2.comp (ContinuousLinearMap.fst ℝ E₁ E₂) +
            P.2.comp (ContinuousLinearMap.snd ℝ E₁ E₂)) :=
        (((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₁ F₂).flip
            (ContinuousLinearMap.fst ℝ E₁ E₂)).continuous.comp
            (continuous_snd.comp (continuous_snd.comp continuous_fst))).add
          (((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₂ F₂).flip
            (ContinuousLinearMap.snd ℝ E₁ E₂)).continuous.comp continuous_snd)
      exact (ContinuousLinearMap.prodL ℝ (E := E₁ × E₂) (F := F₁) (G := F₂)).continuous.comp
        (hf1.prodMk hf2) }

private theorem schur_finrank_range {E₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    (A : E₁ →L[ℝ] E₁) (B : E₂ →L[ℝ] E₁) (C : E₁ →L[ℝ] F₂) (D : E₂ →L[ℝ] F₂)
    (hA : IsUnit A) :
    let M := (blockEquiv E₁ E₂ E₁ F₂).symm ((A, B, C), D)
    let S := D - C.comp ((Ring.inverse A).comp B)
    Module.finrank ℝ (LinearMap.range M.toLinearMap) =
      Module.finrank ℝ E₁ + Module.finrank ℝ (LinearMap.range S.toLinearMap) := by
  intro M S
  have hA_mul : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel A hA
  have hmul_A : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hA
  have hA_comp : ∀ x : E₁, A (Ring.inverse A x) = x := fun x ↦ by
    simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hA_mul x
  have hcomp_A : ∀ x : E₁, Ring.inverse A (A x) = x := fun x ↦ by
    simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hmul_A x
  let eR : (E₁ × E₂) ≃L[ℝ] (E₁ × E₂) :=
    { toFun := fun p ↦ (p.1 - (Ring.inverse A) (B p.2), p.2)
      invFun := fun p ↦ (p.1 + (Ring.inverse A) (B p.2), p.2)
      left_inv := fun ⟨u, v⟩ ↦ by simp
      right_inv := fun ⟨u, v⟩ ↦ by simp
      map_add' := fun p₁ p₂ ↦ Prod.ext (by simp [sub_add_sub_comm]) rfl
      map_smul' := fun c p ↦ Prod.ext (by simp [smul_sub]) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eL : (E₁ × F₂) ≃L[ℝ] (E₁ × F₂) :=
    { toFun := fun p ↦ (p.1, p.2 - C ((Ring.inverse A) p.1))
      invFun := fun p ↦ (p.1, p.2 + C ((Ring.inverse A) p.1))
      left_inv := fun ⟨x, y⟩ ↦ by simp
      right_inv := fun ⟨x, y⟩ ↦ by simp
      map_add' := fun p₁ p₂ ↦ Prod.ext rfl (by simp [sub_add_sub_comm])
      map_smul' := fun c p ↦ Prod.ext rfl (by simp [smul_sub])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hdiag : ((eL : (E₁ × F₂) →L[ℝ] (E₁ × F₂)).comp M).comp (eR : (E₁ × E₂) →L[ℝ] (E₁ × E₂)) =
      A.prodMap S := by
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    apply Prod.ext
    · change A (u - Ring.inverse A (B v)) + B v = A u
      rw [map_sub, hA_comp, sub_add_cancel]
    · change C (u - Ring.inverse A (B v)) + D v -
          C (Ring.inverse A (A (u - Ring.inverse A (B v)) + B v)) =
        D v - C (Ring.inverse A (B v))
      rw [map_add, map_sub, hcomp_A, sub_add_cancel]
      abel
  have hrange_eq :
      Module.finrank ℝ (LinearMap.range M.toLinearMap) =
        Module.finrank ℝ (LinearMap.range (A.prodMap S).toLinearMap) := by
    have h1 : LinearMap.range (((eL : (E₁ × F₂) →L[ℝ] (E₁ × F₂)).comp M).comp
        (eR : (E₁ × E₂) →L[ℝ] (E₁ × E₂))).toLinearMap =
        Submodule.map eL.toLinearEquiv.toLinearMap (LinearMap.range M.toLinearMap) := by
      ext y
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        Submodule.mem_map]
      exact ⟨fun ⟨p, hp⟩ ↦ ⟨M (eR p), ⟨eR p, rfl⟩, hp⟩,
        fun ⟨_, ⟨p, rfl⟩, hy⟩ ↦ ⟨eR.symm p, by simpa using hy⟩⟩
    rw [← hdiag, h1, (eL.toLinearEquiv.submoduleMap (LinearMap.range M.toLinearMap)).finrank_eq]
  have hrange_prod :
      LinearMap.range (A.prodMap S).toLinearMap =
        (⊤ : Submodule ℝ E₁).prod (LinearMap.range S.toLinearMap) := by
    ext ⟨x, y⟩
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_prod,
      Submodule.mem_top, true_and]
    constructor
    · rintro ⟨⟨u, v⟩, h⟩
      exact ⟨v, congrArg Prod.snd h⟩
    · rintro ⟨v, rfl⟩
      exact ⟨(Ring.inverse A x, v), Prod.ext (hA_comp x) rfl⟩
  let eqProd :
      ((⊤ : Submodule ℝ E₁).prod (LinearMap.range S.toLinearMap)) ≃ₗ[ℝ]
        (E₁ × LinearMap.range S.toLinearMap) :=
    { toFun := fun p ↦ (p.val.1, ⟨p.val.2, p.property.2⟩)
      invFun := fun q ↦ ⟨(q.1, q.2.val), trivial, q.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [hrange_eq, hrange_prod, eqProd.finrank_eq, Module.finrank_prod]

private noncomputable def schurOpenPartialHomeomorph (E₁ E₂ F₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] :
    OpenPartialHomeomorph
      (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂))
      (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) :=
  let U : Set (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) :=
    {P | IsUnit P.1.1}
  have hU_open : IsOpen U :=
    Units.isOpen.preimage (continuous_fst.comp continuous_fst)
  have hinv_cont : ContinuousOn (fun P :
      (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) ↦
      P.1.2.2.comp ((Ring.inverse P.1.1).comp P.1.2.1)) U := by
    intro P hP
    have hinv_at : ContinuousAt Ring.inverse P.1.1 := by
      have h0 := NormedRing.inverse_continuousAt hP.unit
      rwa [IsUnit.unit_spec] at h0
    let projA :
        (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) → (E₁ →L[ℝ] E₁) :=
      fun Q ↦ Q.1.1
    have h1 : ContinuousAt (fun Q :
        (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) ↦
        Ring.inverse Q.1.1) P :=
      hinv_at.comp (f := projA) (continuous_fst.comp continuous_fst).continuousAt
    have h2 : ContinuousAt (fun Q :
        (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) ↦
        (Ring.inverse Q.1.1).comp Q.1.2.1) P :=
      (ContinuousLinearMap.compL ℝ E₂ E₁ E₁).continuous₂.continuousAt.comp
        (h1.prodMk (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousAt)
    have h3 : ContinuousAt (fun Q :
        (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) ↦
        Q.1.2.2.comp ((Ring.inverse Q.1.1).comp Q.1.2.1)) P :=
      (ContinuousLinearMap.compL ℝ E₂ E₁ F₂).continuous₂.continuousAt.comp
        ((continuous_snd.comp (continuous_snd.comp continuous_fst)).continuousAt.prodMk h2)
    exact h3.continuousWithinAt
  { toFun := fun P ↦ (P.1, P.2 - P.1.2.2.comp ((Ring.inverse P.1.1).comp P.1.2.1))
    invFun := fun P ↦ (P.1, P.2 + P.1.2.2.comp ((Ring.inverse P.1.1).comp P.1.2.1))
    source := U
    target := U
    map_source' := fun _ hP ↦ hP
    map_target' := fun _ hP ↦ hP
    left_inv' := fun P _ ↦ Prod.ext rfl (sub_add_cancel _ _)
    right_inv' := fun P _ ↦ Prod.ext rfl (add_sub_cancel_right _ _)
    open_source := hU_open
    open_target := hU_open
    continuousOn_toFun :=
      continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.sub hinv_cont)
    continuousOn_invFun :=
      continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.add hinv_cont) }

private theorem contDiffOn_schurTerm {E₁ E₂ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (r : ℕ∞ω) :
    ContDiffOn ℝ r
      (fun P : (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) ↦
        P.1.2.2.comp ((Ring.inverse P.1.1).comp P.1.2.1))
      {P | IsUnit P.1.1} := by
  intro P hP
  have hinv_at : ContDiffAt ℝ r Ring.inverse P.1.1 := by
    have h0 := contDiffAt_ringInverse (n := r) ℝ hP.unit
    rwa [IsUnit.unit_spec] at h0
  have hA : ContDiffAt ℝ r (fun Q :
      (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) ↦
      Ring.inverse Q.1.1) P :=
    hinv_at.comp P (contDiff_fst.comp contDiff_fst).contDiffAt
  have hB : ContDiffAt ℝ r (fun Q :
      (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) ↦ Q.1.2.1) P :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
  have hC : ContDiffAt ℝ r (fun Q :
      (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) ↦ Q.1.2.2) P :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
  exact (hC.clm_comp (hA.clm_comp hB)).contDiffWithinAt

private theorem exists_schur_sliceChart {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} (hk : k ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F))
    {L₀ : E →L[ℝ] F} (hL₀ : L₀ ∈ linearCorankStratum E F k) :
    let m := min (Module.finrank ℝ E) (Module.finrank ℝ F) - k
    let p := Module.finrank ℝ E - m
    let q := Module.finrank ℝ F - m
    let E₁ := Fin m → ℝ
    let E₂ := Fin p → ℝ
    let F₂ := Fin q → ℝ
    ∃ e : OpenPartialHomeomorph (E →L[ℝ] F)
        (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)),
      L₀ ∈ e.source ∧
      TauCeti.IsSliceChart e (Set.univ ×ˢ ({0} : Set (E₂ →L[ℝ] F₂)))
        (linearCorankStratum E F k) ∧
      (∀ r : ℕ∞ω, ContMDiffOn 𝓘(ℝ, E →L[ℝ] F)
        𝓘(ℝ, ((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) r e e.source) ∧
      (∀ r : ℕ∞ω, ContMDiffOn
        𝓘(ℝ, ((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂))
        𝓘(ℝ, E →L[ℝ] F) r e.symm e.target) ∧
      (∀ H : E →L[ℝ] F,
        ((mfderiv 𝓘(ℝ, E →L[ℝ] F)
          𝓘(ℝ, ((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) e L₀) H).2 = 0 ↔
          ∀ v ∈ LinearMap.ker L₀.toLinearMap, H v ∈ LinearMap.range L₀.toLinearMap) := by
  intro m p q E₁ E₂ F₂
  have hm : Module.finrank ℝ (LinearMap.range L₀.toLinearMap) = m :=
    (linearCorank_eq_iff L₀ hk).1 hL₀
  obtain ⟨eE, eF, hker, hrange, hblk₀⟩ := exists_block_splitting L₀ hm
  let conj : (E →L[ℝ] F) ≃L[ℝ] ((E₁ × E₂) →L[ℝ] (E₁ × F₂)) :=
    eE.arrowCongr eF
  let Φ : (E →L[ℝ] F) ≃L[ℝ] (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) :=
    conj.trans (blockEquiv E₁ E₂ E₁ F₂)
  have hΦL₀ : Φ L₀ = ((1, 0, 0), 0) := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · apply ContinuousLinearMap.ext; intro u
      change (eF (L₀ (eE.symm (u, 0)))).1 = u; rw [hblk₀]
    · apply ContinuousLinearMap.ext; intro v
      change (eF (L₀ (eE.symm (0, v)))).1 = 0; rw [hblk₀]
    · apply ContinuousLinearMap.ext; intro u
      change (eF (L₀ (eE.symm (u, 0)))).2 = 0; rw [hblk₀]
    · apply ContinuousLinearMap.ext; intro v
      change (eF (L₀ (eE.symm (0, v)))).2 = 0; rw [hblk₀]
  let ψ := schurOpenPartialHomeomorph E₁ E₂ F₂
  let e : OpenPartialHomeomorph (E →L[ℝ] F)
      (((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) :=
    Φ.toHomeomorph.transOpenPartialHomeomorph ψ
  have hL₀_src : L₀ ∈ e.source := by
    change IsUnit (Φ L₀).1.1
    rw [hΦL₀]
    exact isUnit_one
  refine ⟨e, hL₀_src, ?_, ?_, ?_, ?_⟩
  · refine TauCeti.isSliceChart_iff.2 fun L hL ↦ ?_
    rcases hΦ : Φ L with ⟨⟨A, B, C⟩, D⟩
    have hunit : IsUnit A := by simpa [e, ψ, schurOpenPartialHomeomorph, hΦ] using hL
    have hconj : conj L = (blockEquiv E₁ E₂ E₁ F₂).symm ((A, B, C), D) := by
      rw [← hΦ]
      simp [Φ]
    have hcorank : linearCorank L = linearCorank (conj L) := by
      change linearCorank L =
        linearCorank (((eF : F →L[ℝ] E₁ × F₂).comp L).comp (eE.symm : E₁ × E₂ →L[ℝ] E))
      exact (linearCorank_equiv_comp_equiv eF L eE.symm).symm
    have he2 : (e L).2 = D - C.comp ((Ring.inverse A).comp B) := by
      change (ψ (Φ L)).2 = _
      rw [hΦ]
      rfl
    have hfin_conj :
        Module.finrank ℝ (LinearMap.range (conj L).toLinearMap) =
          m + Module.finrank ℝ (LinearMap.range (e L).2.toLinearMap) := by
      rw [hconj, he2]
      have hschur := schur_finrank_range A B C D hunit
      have hE₁ : Module.finrank ℝ E₁ = m := Module.finrank_fin_fun ℝ
      rwa [hE₁] at hschur
    have hmin_eq :
        min (Module.finrank ℝ (E₁ × E₂)) (Module.finrank ℝ (E₁ × F₂)) =
          min (Module.finrank ℝ E) (Module.finrank ℝ F) := by
      rw [← eE.toLinearEquiv.finrank_eq, ← eF.toLinearEquiv.finrank_eq]
    have hle_min :
        Module.finrank ℝ (LinearMap.range (conj L).toLinearMap) ≤
          min (Module.finrank ℝ E) (Module.finrank ℝ F) := by
      rw [← hmin_eq]
      exact finrank_range_le_min (conj L)
    change linearCorank L = k ↔ e L ∈ Set.univ ×ˢ ({0} : Set (E₂ →L[ℝ] F₂))
    simp only [mem_prod, mem_univ, mem_singleton_iff, true_and]
    rw [hcorank, linearCorank_def, hmin_eq, hfin_conj]
    rw [hfin_conj] at hle_min
    have hS0 : Module.finrank ℝ (LinearMap.range (e L).2.toLinearMap) = 0 ↔ (e L).2 = 0 := by
      rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      exact ⟨fun h ↦ ContinuousLinearMap.ext fun v ↦ by simpa using LinearMap.congr_fun h v,
        fun h ↦ by simp [h]⟩
    rw [← hS0]
    omega
  · intro r
    rw [contMDiffOn_iff_contDiffOn]
    have hψ : ContDiffOn ℝ r ψ {P | IsUnit P.1.1} :=
      contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.sub (contDiffOn_schurTerm r))
    exact hψ.comp Φ.contDiff.contDiffOn fun _ hL ↦ hL
  · intro r
    rw [contMDiffOn_iff_contDiffOn]
    have hψsymm : ContDiffOn ℝ r ψ.symm {P | IsUnit P.1.1} :=
      contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.add (contDiffOn_schurTerm r))
    exact Φ.symm.contDiff.comp_contDiffOn hψsymm
  · intro H
    have hψ_diff : ContDiffAt ℝ 1 ψ (Φ L₀) := by
      have hψ : ContDiffOn ℝ 1 ψ {P | IsUnit P.1.1} :=
        contDiff_fst.contDiffOn.prodMk (contDiff_snd.contDiffOn.sub (contDiffOn_schurTerm 1))
      exact hψ.contDiffAt (ψ.open_source.mem_nhds hL₀_src)
    have he_diff : DifferentiableAt ℝ e L₀ :=
      (hψ_diff.comp L₀ Φ.contDiff.contDiffAt).differentiableAt one_ne_zero
    let fA : (E →L[ℝ] F) → (E₁ →L[ℝ] E₁) := fun L ↦ (Φ L).1.1
    let fB : (E →L[ℝ] F) → (E₂ →L[ℝ] E₁) := fun L ↦ (Φ L).1.2.1
    let fC : (E →L[ℝ] F) → (E₁ →L[ℝ] F₂) := fun L ↦ (Φ L).1.2.2
    let fD : (E →L[ℝ] F) →L[ℝ] (E₂ →L[ℝ] F₂) :=
      (ContinuousLinearMap.snd ℝ _ _).comp Φ.toContinuousLinearMap
    have hinv_diff : DifferentiableAt ℝ (fun L ↦ Ring.inverse (fA L)) L₀ := by
      have hunit0 : IsUnit (fA L₀) := hL₀_src
      have hinv0 : ContDiffAt ℝ 1 Ring.inverse (fA L₀) := by
        have h0 := contDiffAt_ringInverse (n := (1 : ℕ∞ω)) ℝ hunit0.unit
        rwa [IsUnit.unit_spec] at h0
      have h1 : ContDiffAt ℝ 1 (fun L ↦ Ring.inverse (fA L)) L₀ :=
        hinv0.comp L₀ ((contDiff_fst.comp contDiff_fst).comp Φ.contDiff).contDiffAt
      exact h1.differentiableAt one_ne_zero
    have hB_diff : DifferentiableAt ℝ fB L₀ :=
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).comp
        Φ.contDiff).contDiffAt.differentiableAt one_ne_zero
    have hC_diff : DifferentiableAt ℝ fC L₀ :=
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).comp
        Φ.contDiff).contDiffAt.differentiableAt one_ne_zero
    have hAB_diff : DifferentiableAt ℝ (fun L ↦ (Ring.inverse (fA L)).comp (fB L)) L₀ :=
      hinv_diff.clm_comp hB_diff
    have hQ_diff : HasFDerivAt (fun L ↦ (fC L).comp ((Ring.inverse (fA L)).comp (fB L)))
        (0 : (E →L[ℝ] F) →L[ℝ] (E₂ →L[ℝ] F₂)) L₀ := by
      have h := hC_diff.hasFDerivAt.clm_comp hAB_diff.hasFDerivAt
      have hB0 : fB L₀ = 0 := by simp [fB, hΦL₀]
      have hC0 : fC L₀ = 0 := by simp [fC, hΦL₀]
      simpa [hB0, hC0] using h
    have hsnd_diff : HasFDerivAt (fun L ↦ (e L).2) fD L₀ := by
      have hsub := fD.hasFDerivAt.fun_sub hQ_diff
      rw [sub_zero] at hsub
      exact hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hsnd_eq :
        ((mfderiv 𝓘(ℝ, E →L[ℝ] F)
          𝓘(ℝ, ((E₁ →L[ℝ] E₁) × (E₂ →L[ℝ] E₁) × (E₁ →L[ℝ] F₂)) × (E₂ →L[ℝ] F₂)) e L₀) H).2 =
        fD H := by
      have h1 : HasFDerivAt (fun L ↦ (e L).2)
          ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ e L₀)) L₀ :=
        he_diff.hasFDerivAt.snd
      have h2 := h1.unique hsnd_diff
      rw [mfderiv_eq_fderiv]
      exact DFunLike.congr_fun h2 H
    rw [hsnd_eq]
    constructor
    · intro h0 v hv
      have hv1 : (eE v).1 = 0 := (hker v).1 hv
      have hveq : v = eE.symm (0, (eE v).2) := by
        have hp : eE v = (0, (eE v).2) := Prod.ext hv1 rfl
        rw [← hp, eE.symm_apply_apply]
      rw [hrange, hveq]
      exact DFunLike.congr_fun h0 (eE v).2
    · intro hH
      apply ContinuousLinearMap.ext
      intro v₂
      change (eF (H (eE.symm (0, v₂)))).2 = 0
      rw [← hrange]
      exact hH (eE.symm (0, v₂)) ((hker _).2 (by simp))

private theorem finrank_continuousLinearMap {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    Module.finrank ℝ (A →L[ℝ] B) = Module.finrank ℝ A * Module.finrank ℝ B := by
  have heq : Module.finrank ℝ (A →L[ℝ] B) = Module.finrank ℝ (A →ₗ[ℝ] B) :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := A) (F' := B)).symm.finrank_eq
  rw [heq, Module.finrank_linearMap]

/-- **Schur-complement slice chart theorem.** For finite-dimensional real normed spaces `E` and `F`,
every regularity `r : ℕ∞ω`, and every `k ≤ min (finrank ℝ E) (finrank ℝ F)`, the corank-`k`
determinantal stratum `linearCorankStratum E F k` is a `C^r` embedded submanifold of `E →L[ℝ] F`
of dimension `finrank ℝ E * finrank ℝ F - corankCodim (finrank ℝ E) (finrank ℝ F) k`. -/
theorem isEmbeddedSubmanifold_linearCorankStratum
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (r : ℕ∞ω) {k : ℕ} (hk : k ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F)) :
    IsEmbeddedSubmanifold 𝓘(ℝ, E →L[ℝ] F) r
      (Module.finrank ℝ E * Module.finrank ℝ F -
        corankCodim (Module.finrank ℝ E) (Module.finrank ℝ F) k)
      (linearCorankStratum E F k) := by
  let m := min (Module.finrank ℝ E) (Module.finrank ℝ F) - k
  let p := Module.finrank ℝ E - m
  let q := Module.finrank ℝ F - m
  have hm_le_n : m ≤ Module.finrank ℝ E := le_trans (Nat.sub_le _ _) (min_le_left _ _)
  have hm_le_ℓ : m ≤ Module.finrank ℝ F := le_trans (Nat.sub_le _ _) (min_le_right _ _)
  have hcod : corankCodim (Module.finrank ℝ E) (Module.finrank ℝ F) k = p * q :=
    corankCodim_eq_mul_sub hk
  have hblk_sum : m * m + p * m + m * q + p * q = Module.finrank ℝ E * Module.finrank ℝ F := by
    have h1 : m + p = Module.finrank ℝ E := Nat.add_sub_of_le hm_le_n
    have h2 : m + q = Module.finrank ℝ F := Nat.add_sub_of_le hm_le_ℓ
    nlinarith
  refine isEmbeddedSubmanifold_of_sliceCharts
    (F := ((Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) ×
      ((Fin p → ℝ) →L[ℝ] (Fin m → ℝ)) × ((Fin m → ℝ) →L[ℝ] (Fin q → ℝ)))
    (G := (Fin p → ℝ) →L[ℝ] (Fin q → ℝ)) ?_ ?_ fun L₀ hL₀ ↦ ?_
  · simp only [Module.finrank_prod, finrank_continuousLinearMap, Module.finrank_fin_fun]
    rw [hcod]
    omega
  · simp only [Module.finrank_prod, finrank_continuousLinearMap, Module.finrank_fin_fun]
    omega
  · obtain ⟨e, hsrc, hslice, he, hesymm, -⟩ := exists_schur_sliceChart hk hL₀
    exact ⟨e, hsrc, hslice, he r, hesymm r⟩

/-- **Intrinsic tangent space of the corank-`k` stratum.** At every
`L₀ ∈ linearCorankStratum E F k` (`k ≤ min (finrank ℝ E) (finrank ℝ F)`), a continuous linear map
`H : E →L[ℝ] F` lies in the intrinsic tangent subspace of `linearCorankStratum E F k` at `L₀` if
and only if `H` maps `ker L₀` into `range L₀`. -/
theorem submanifoldTangentSubspace_linearCorankStratum
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {k : ℕ} (hk : k ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F))
    {L₀ : E →L[ℝ] F} (hL₀ : L₀ ∈ linearCorankStratum E F k) (H : E →L[ℝ] F) :
    H ∈ submanifoldTangentSubspace 𝓘(ℝ, E →L[ℝ] F) (linearCorankStratum E F k) L₀ ↔
      ∀ v ∈ LinearMap.ker L₀.toLinearMap, H v ∈ LinearMap.range L₀.toLinearMap := by
  obtain ⟨e, hsrc, hslice, he, hesymm, hderiv⟩ := exists_schur_sliceChart hk hL₀
  rw [submanifoldTangentSubspace_eq_ker_snd_mfderiv (r := 1) le_rfl hsrc hL₀ hslice (he 1)
    (hesymm 1)]
  exact hderiv H

end SchurComplement

/-! ### Nontrivial witnesses on `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)` -/

section Witnesses

/-- Positive witness: `(Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)` contains an explicit rank-`1` projection in
`linearCorankStratum (Fin 2 → ℝ) (Fin 2 → ℝ) 1`. -/
theorem exists_mem_linearCorankStratum_finTwo_one :
    ∃ L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ), L ∈ linearCorankStratum (Fin 2 → ℝ) (Fin 2 → ℝ) 1 := by
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  let P : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight e₀
  refine ⟨P, ?_⟩
  rw [mem_linearCorankStratum_iff, linearCorank_eq_iff P (by simp)]
  have hrange : LinearMap.range P.toLinearMap = ℝ ∙ e₀ := by
    ext y
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton, P,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x 0, hx⟩, fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, ha⟩⟩
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [e₀] at h0
  rw [hrange, finrank_span_singleton he₀]
  simp

/-- Negative witness: the identity on `Fin 2 → ℝ` has corank `0` and does not belong to
`linearCorankStratum (Fin 2 → ℝ) (Fin 2 → ℝ) 1`. -/
theorem id_notMem_linearCorankStratum_finTwo_one :
    ContinuousLinearMap.id ℝ (Fin 2 → ℝ) ∉ linearCorankStratum (Fin 2 → ℝ) (Fin 2 → ℝ) 1 := by
  rw [mem_linearCorankStratum_iff, linearCorank_def]
  have hrange : LinearMap.range (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).toLinearMap = ⊤ :=
    LinearMap.range_id
  rw [hrange, finrank_top]
  simp

/-- Negative witness: the zero map on `Fin 2 → ℝ` has corank `2` and does not belong to
`linearCorankStratum (Fin 2 → ℝ) (Fin 2 → ℝ) 1`. -/
theorem zero_notMem_linearCorankStratum_finTwo_one :
    (0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) ∉ linearCorankStratum (Fin 2 → ℝ) (Fin 2 → ℝ) 1 := by
  rw [mem_linearCorankStratum_iff, linearCorank_zero]
  simp

end Witnesses

end Manifold
