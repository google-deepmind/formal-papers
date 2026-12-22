module

public import PaperLib.RingTheory.LaurentSeries.PolarDecomposition
public import PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.Basic

/-!
# Virtual-Dimension Formulas, Multiplication Shifts, and Residue Orthogonality on `Gr(K)`

Over a field $K$, this module establishes the lattice-quotient and Fredholm index formulas, the
Laurent multiplication shift action, and the involutive residue-form orthogonal complement on the
algebraic Sato Grassmannian `SatoGrassmannian K`:

1. **Lattice-quotient and Fredholm index formulas**: `SatoGrassmannian.index_ofLattice`,
   `SatoGrassmannian.index_basePoint`, `SatoGrassmannian.finiteDimensional_quotient_lattice`,
   `SatoGrassmannian.index_eq_finrank_quotient_sub`,
   `SatoGrassmannian.finiteDimensional_inf_polarSubmodule`,
   `SatoGrassmannian.finiteDimensional_quotient_map_integralProj`, and
   `SatoGrassmannian.index_eq_fredholm_integralProj`.
2. **Laurent multiplication shift**: `IsSatoSubspace.map_mulLeft`, `SatoGrassmannian.mulShift`,
   functoriality (`SatoGrassmannian.mulShift_one`, `SatoGrassmannian.mulShift_mul`), and
   `SatoGrassmannian.index_mulShift`.
3. **Residue-form orthogonality**: `IsSatoSubspace.orthogonal`, `SatoGrassmannian.orthogonal`,
   `SatoGrassmannian.index_orthogonal`, `SatoGrassmannian.orthogonal_orthogonal`, and the bundled
   involution `SatoGrassmannian.orthogonalEquiv`.

## Main declarations

- `LaurentSeries.SatoGrassmannian.index_ofLattice`,
  `LaurentSeries.SatoGrassmannian.index_basePoint`,
  `LaurentSeries.SatoGrassmannian.finiteDimensional_quotient_lattice`,
  `LaurentSeries.SatoGrassmannian.index_eq_finrank_quotient_sub`,
  `LaurentSeries.SatoGrassmannian.finiteDimensional_inf_polarSubmodule`,
  `LaurentSeries.SatoGrassmannian.finiteDimensional_quotient_map_integralProj`,
  `LaurentSeries.SatoGrassmannian.index_eq_fredholm_integralProj`
- `LaurentSeries.IsSatoSubspace.map_mulLeft`, `LaurentSeries.SatoGrassmannian.mulShift`,
  `LaurentSeries.SatoGrassmannian.index_mulShift`
- `LaurentSeries.IsSatoSubspace.orthogonal`, `LaurentSeries.SatoGrassmannian.orthogonal`,
  `LaurentSeries.SatoGrassmannian.index_orthogonal`,
  `LaurentSeries.SatoGrassmannian.orthogonal_orthogonal`,
  `LaurentSeries.SatoGrassmannian.orthogonalEquiv`

## References

* Alexander Alexandrov, *On W-operators and superintegrability for dessins d'enfant*,
  arXiv:2212.10952 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open HahnSeries
open scoped LaurentSeries PowerSeries

namespace LaurentSeries

section IndexHelpers

variable {K : Type*} [Field K]

private lemma finrank_quotient_comap_eq_zero_of_le {W₁ W₂ : Submodule K K⸨X⸩} (h : W₁ ≤ W₂) :
    Module.finrank K (W₁ ⧸ W₂.comap W₁.subtype) = 0 := by
  have _ : Subsingleton (W₁ ⧸ W₂.comap W₁.subtype) :=
    Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_eq_top.mpr h)
  exact Module.finrank_zero_of_subsingleton

private lemma isCommensurable_of_le_of_finiteDimensional {W M : Submodule K K⸨X⸩} (hMW : M ≤ W)
    (hfin : FiniteDimensional K (W ⧸ M.comap W.subtype)) :
    IsCommensurable W M := by
  have _ : Subsingleton (M ⧸ M.comap M.subtype) :=
    Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_eq_top.mpr le_rfl)
  rw [isCommensurable_iff, inf_eq_right.mpr hMW]
  exact ⟨hfin, inferInstance⟩

private lemma quotient_comap_inclusion_injective {W₁ W₂ N : Submodule K K⸨X⸩} (hW : W₁ ≤ W₂) :
    Function.Injective
      (Submodule.mapQ (N.comap W₁.subtype) (N.comap W₂.subtype) (Submodule.inclusion hW)
        fun _ hx ↦ hx) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change (Submodule.Quotient.mk ⟨x.val, hW x.property⟩ : W₂ ⧸ N.comap W₂.subtype) = 0 at hq
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hq
  exact (Submodule.Quotient.mk_eq_zero _).mpr hq

private lemma finrank_quotient_comap_eq_finrank_map_mkQ {W U N : Submodule K K⸨X⸩} (hWU : W ≤ U) :
    Module.finrank K (W ⧸ N.comap W.subtype) =
      Module.finrank K ↥((W.comap U.subtype).map (N.comap U.subtype).mkQ) := by
  let f := Submodule.mapQ (N.comap W.subtype) (N.comap U.subtype) (Submodule.inclusion hWU)
    fun _ hx ↦ hx
  have hrange : LinearMap.range f = (W.comap U.subtype).map (N.comap U.subtype).mkQ := by
    ext q
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨⟨w, _⟩, hwW, hq⟩ ↦ ⟨Submodule.Quotient.mk ⟨w, hwW⟩, hq⟩⟩
    obtain ⟨⟨w, hwW⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨⟨w, hWU hwW⟩, hwW, hx⟩
  rw [← LinearMap.finrank_range_of_inj (quotient_comap_inclusion_injective hWU), hrange]

end IndexHelpers

section IndexFormulas

variable {K : Type*} [Field K]

namespace SatoGrassmannian

/-- The Sato virtual dimension of the shifted valuation lattice $U_a$ is $-a$. -/
@[simp, grind =] theorem index_ofLattice (a : ℤ) : (ofLattice K a).index = -a := by
  rw [index_def, toSubmodule_ofLattice]
  rcases le_or_gt 0 a with ha | ha
  · have hinf : TauCeti.LaurentSeries.lattice K K a ⊓ TauCeti.LaurentSeries.lattice K K 0 =
        TauCeti.LaurentSeries.lattice K K a :=
      inf_eq_left.mpr (TauCeti.LaurentSeries.lattice_antitone ha)
    rw [relDim_def, hinf, finrank_quotient_comap_eq_zero_of_le le_rfl,
      TauCeti.LaurentSeries.finrank_latticeQuotient, Module.finrank_self, mul_one]; omega
  · have hinf : TauCeti.LaurentSeries.lattice K K a ⊓ TauCeti.LaurentSeries.lattice K K 0 =
        TauCeti.LaurentSeries.lattice K K 0 :=
      inf_eq_right.mpr (TauCeti.LaurentSeries.lattice_antitone ha.le)
    rw [relDim_def, hinf, finrank_quotient_comap_eq_zero_of_le le_rfl,
      TauCeti.LaurentSeries.finrank_latticeQuotient, Module.finrank_self, mul_one]; omega

/-- The basepoint $U_0 = K\llbracket X \rrbracket$ has Sato virtual dimension $0$. -/
@[simp, grind =] theorem index_basePoint : (basePoint K).index = 0 := by
  rw [basePoint_def, index_ofLattice, neg_zero]

/-- For every $W \in \mathrm{Gr}(K)$ and every $b \in \mathbb{Z}$, the quotient
$W / (W \cap U_b)$ (and in particular $W / U_b$ when $U_b \subseteq W$) is finite-dimensional. -/
theorem finiteDimensional_quotient_lattice (W : SatoGrassmannian K) (b : ℤ) :
    FiniteDimensional K
      (W.toSubmodule ⧸ (TauCeti.LaurentSeries.lattice K K b).comap W.toSubmodule.subtype) := by
  have h1 := (W.isCommensurable (ofLattice K b)).1
  exact LinearEquiv.finiteDimensional
    (Submodule.quotEquivOfEq
      ((W.toSubmodule ⊓ (ofLattice K b).toSubmodule).comap W.toSubmodule.subtype) _
      (by ext x; simp))

/-- **Lattice-quotient index formula**: for every $W \in \mathrm{Gr}(K)$ and $b \in \mathbb{Z}$
with $U_b \subseteq W$, $\mathrm{ind}(W) = \dim_K(W / U_b) - b$. -/
theorem index_eq_finrank_quotient_sub (W : SatoGrassmannian K) {b : ℤ}
    (hb : TauCeti.LaurentSeries.lattice K K b ≤ W.toSubmodule) :
    W.index =
      (Module.finrank K
        (W.toSubmodule ⧸ (TauCeti.LaurentSeries.lattice K K b).comap W.toSubmodule.subtype) : ℤ) -
        b := by
  have hrel := relDim_eq_index_sub_index W (ofLattice K b)
  have hinf : W.toSubmodule ⊓ (ofLattice K b).toSubmodule =
      TauCeti.LaurentSeries.lattice K K b := by
    rw [toSubmodule_ofLattice, inf_eq_right.mpr hb]
  rw [index_ofLattice, sub_neg_eq_add, relDim_def, hinf, toSubmodule_ofLattice,
    finrank_quotient_comap_eq_zero_of_le le_rfl] at hrel
  omega

private noncomputable def infPolarToQuotientLattice (W : SatoGrassmannian K) :
    ↥(W.toSubmodule ⊓ polarSubmodule K K) →ₗ[K]
      (W.toSubmodule ⧸
        (W.toSubmodule ⊓ TauCeti.LaurentSeries.lattice K K 0).comap W.toSubmodule.subtype) :=
  ((W.toSubmodule ⊓ TauCeti.LaurentSeries.lattice K K 0).comap
    W.toSubmodule.subtype).mkQ.comp (Submodule.inclusion inf_le_left)

private lemma injective_infPolarToQuotientLattice (W : SatoGrassmannian K) :
    Function.Injective (infPolarToQuotientLattice W) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  change (Submodule.Quotient.mk ⟨x.val, x.property.1⟩ :
    W.toSubmodule ⧸
      (W.toSubmodule ⊓ TauCeti.LaurentSeries.lattice K K 0).comap W.toSubmodule.subtype) = 0 at hx
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hx
  apply Subtype.ext; ext n; change x.val.coeff n = 0
  rcases lt_or_ge n 0 with hn | hn
  · exact TauCeti.LaurentSeries.coeff_eq_zero_of_mem_lattice hx.2 hn
  · exact mem_polarSubmodule_iff.mp x.property.2 n hn

/-- For every $W \in \mathrm{Gr}(K)$, the kernel $W \cap K((X))_-$ of $\pi_+|_{W}$ is
finite-dimensional over $K$. -/
theorem finiteDimensional_inf_polarSubmodule (W : SatoGrassmannian K) :
    FiniteDimensional K ↥(W.toSubmodule ⊓ polarSubmodule K K) := by
  have hW_fin := W.isCommensurable_lattice_zero.1
  exact FiniteDimensional.of_injective (infPolarToQuotientLattice W)
    (injective_infPolarToQuotientLattice W)

/-- For every $W \in \mathrm{Gr}(K)$, the cokernel $U_0 / \pi_+(W)$ of $\pi_+|_{W}$ is
finite-dimensional over $K$. -/
theorem finiteDimensional_quotient_map_integralProj (W : SatoGrassmannian K) :
    FiniteDimensional K
      (TauCeti.LaurentSeries.lattice K K 0 ⧸
        (W.toSubmodule.map (integralProj K)).comap
          (TauCeti.LaurentSeries.lattice K K 0).subtype) := by
  let U₀ := TauCeti.LaurentSeries.lattice K K 0
  have hU₀_fin := W.isCommensurable_lattice_zero.2
  have hWU₀P : W.toSubmodule ⊓ U₀ ≤ W.toSubmodule.map (integralProj K) := fun x hx ↦
    ⟨x, hx.1, by rw [integralProj_def, tailCutoffProj_eq_self_of_mem K hx.2]⟩
  exact FiniteDimensional.of_surjective (Submodule.factor (Submodule.comap_mono hWU₀P))
    (Submodule.factor_surjective (Submodule.comap_mono hWU₀P))

/-- **Fredholm integral-projection index formula**: for every $W \in \mathrm{Gr}(K)$,
$\mathrm{ind}(W) = \dim_K(W \cap K((X))_-) - \dim_K(U_0 / \pi_+(W))$. -/
theorem index_eq_fredholm_integralProj (W : SatoGrassmannian K) :
    W.index =
      (Module.finrank K ↥(W.toSubmodule ⊓ polarSubmodule K K) : ℤ) -
        (Module.finrank K
          (TauCeti.LaurentSeries.lattice K K 0 ⧸
            (W.toSubmodule.map (integralProj K)).comap
              (TauCeti.LaurentSeries.lattice K K 0).subtype) : ℤ) := by
  let U₀ := TauCeti.LaurentSeries.lattice K K 0
  let P := W.toSubmodule.map (integralProj K)
  have hW_fin := W.isCommensurable_lattice_zero.1
  have hU₀_fin := W.isCommensurable_lattice_zero.2
  have hPU₀ : P ≤ U₀ := by
    rintro _ ⟨w, -, rfl⟩
    have hmem : integralProj K w ∈ LinearMap.range (integralProj K (V := K)) :=
      LinearMap.mem_range_self _ w
    rwa [range_integralProj K] at hmem
  have hWU₀P : W.toSubmodule ⊓ U₀ ≤ P := fun x hx ↦
    ⟨x, hx.1, by rw [integralProj_def, tailCutoffProj_eq_self_of_mem K hx.2]⟩
  have hU₀P_fin : FiniteDimensional K (U₀ ⧸ P.comap U₀.subtype) :=
    W.finiteDimensional_quotient_map_integralProj
  have hPWU₀_fin : FiniteDimensional K (P ⧸ (W.toSubmodule ⊓ U₀).comap P.subtype) :=
    FiniteDimensional.of_injective _ (quotient_comap_inclusion_injective hPU₀)
  have hU_add :
      (Module.finrank K (U₀ ⧸ (W.toSubmodule ⊓ U₀).comap U₀.subtype) : ℤ) =
        (Module.finrank K (U₀ ⧸ P.comap U₀.subtype) : ℤ) +
          (Module.finrank K (P ⧸ (W.toSubmodule ⊓ U₀).comap P.subtype) : ℤ) := by
    have hcoc := (isCommensurable_of_le_of_finiteDimensional hPU₀ hU₀P_fin).relDim_add_relDim
      (isCommensurable_of_le_of_finiteDimensional hWU₀P hPWU₀_fin)
    rw [relDim_def, relDim_def, relDim_def, inf_eq_right.mpr hPU₀, inf_eq_right.mpr hWU₀P,
      inf_eq_right.mpr (le_trans hWU₀P hPU₀),
      finrank_quotient_comap_eq_zero_of_le (W₁ := P) le_rfl,
      finrank_quotient_comap_eq_zero_of_le (W₁ := W.toSubmodule ⊓ U₀) le_rfl,
      Nat.cast_zero, sub_zero, sub_zero, sub_zero] at hcoc
    exact hcoc.symm
  let ι := infPolarToQuotientLattice W
  have hι_inj : Function.Injective ι := injective_infPolarToQuotientLattice W
  let πW : W.toSubmodule →ₗ[K] P :=
    (integralProj K).restrict (p := W.toSubmodule) (q := P) fun w hw ↦ ⟨w, hw, rfl⟩
  let ψ : (W.toSubmodule ⧸ (W.toSubmodule ⊓ U₀).comap W.toSubmodule.subtype) →ₗ[K]
      (P ⧸ (W.toSubmodule ⊓ U₀).comap P.subtype) :=
    Submodule.mapQ _ _ πW fun x hx ↦ by
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx ⊢
      have heq : (πW x : K⸨X⸩) = x.val := by
        change integralProj K x.val = x.val
        rw [integralProj_def, tailCutoffProj_eq_self_of_mem K hx.2]
      rwa [heq]
  have hψ_surj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨⟨_, w, hw, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk ⟨w, hw⟩, rfl⟩
  have hkerW : LinearMap.ker ψ = LinearMap.range ι := by
    ext q; obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    change (Submodule.Quotient.mk (πW ⟨w, hw⟩) : P ⧸ (W.toSubmodule ⊓ U₀).comap P.subtype) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have hp_eq : polarProj K w = w - integralProj K w :=
        eq_sub_of_add_eq (polarProj_add_integralProj_apply K w)
      have hpW : polarProj K w ∈ W.toSubmodule := hp_eq ▸ W.toSubmodule.sub_mem hw h.1
      have hpP : polarProj K w ∈ polarSubmodule K K := by
        have hmem : polarProj K w ∈ LinearMap.range (polarProj K (V := K)) :=
          LinearMap.mem_range_self _ w
        rwa [range_polarProj K] at hmem
      refine ⟨⟨polarProj K w, hpW, hpP⟩, ?_⟩
      change (Submodule.Quotient.mk ⟨polarProj K w, hpW⟩ :
        W.toSubmodule ⧸ (W.toSubmodule ⊓ U₀).comap W.toSubmodule.subtype) =
        Submodule.Quotient.mk ⟨w, hw⟩
      rw [Submodule.Quotient.eq, Submodule.mem_comap]
      change polarProj K w - w ∈ W.toSubmodule ⊓ U₀
      rw [hp_eq, sub_sub_cancel_left]
      exact (W.toSubmodule ⊓ U₀).neg_mem h
    · change (Submodule.Quotient.mk ⟨x.val, x.property.1⟩ :
        W.toSubmodule ⧸ (W.toSubmodule ⊓ U₀).comap W.toSubmodule.subtype) =
        Submodule.Quotient.mk ⟨w, hw⟩ at hx
      rw [Submodule.Quotient.eq, Submodule.mem_comap] at hx
      have hx_int : integralProj K x.val = 0 := by
        have hmem : x.val ∈ LinearMap.ker (integralProj K (V := K)) := by
          rw [ker_integralProj K]; exact x.property.2
        exact LinearMap.mem_ker.mp hmem
      have hwx : w - x.val ∈ W.toSubmodule ⊓ U₀ := by
        have hx' : x.val - w ∈ W.toSubmodule ⊓ U₀ := hx
        simpa only [neg_sub] using (W.toSubmodule ⊓ U₀).neg_mem hx'
      have hint_w : integralProj K w = w - x.val := by
        have h1 : integralProj K (w - x.val) = w - x.val := by
          rw [integralProj_def, tailCutoffProj_eq_self_of_mem K hwx.2]
        rwa [map_sub, hx_int, sub_zero] at h1
      change integralProj K w ∈ W.toSubmodule ⊓ U₀
      rwa [hint_w]
  have hrnW := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, hkerW,
    LinearMap.finrank_range_of_inj hι_inj] at hrnW
  rw [index_def, relDim_def]
  change (Module.finrank K (W.toSubmodule ⧸ (W.toSubmodule ⊓ U₀).comap W.toSubmodule.subtype) : ℤ) -
      (Module.finrank K (U₀ ⧸ (W.toSubmodule ⊓ U₀).comap U₀.subtype) : ℤ) =
    (Module.finrank K ↥(W.toSubmodule ⊓ polarSubmodule K K) : ℤ) -
      (Module.finrank K (U₀ ⧸ P.comap U₀.subtype) : ℤ)
  rw [← hrnW, hU_add, Nat.cast_add]
  ring

end SatoGrassmannian

end IndexFormulas

section MulShift

variable {K : Type*} [Field K]

private noncomputable def mulLeftLinearEquiv {f : K⸨X⸩} (hf : f ≠ 0) : K⸨X⸩ ≃ₗ[K] K⸨X⸩ :=
  LinearEquiv.ofLinearMap (LinearMap.mulLeft K f) (LinearMap.mulLeft K f⁻¹)
    (LinearMap.ext fun g ↦ by
      change f * (f⁻¹ * g) = g; rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul])
    (LinearMap.ext fun g ↦ by
      change f⁻¹ * (f * g) = g; rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul])

private lemma map_mulLeft_lattice {f : K⸨X⸩} (hf : f ≠ 0) (c : ℤ) :
    (TauCeti.LaurentSeries.lattice K K c).map (LinearMap.mulLeft K f) =
      TauCeti.LaurentSeries.lattice K K (c + f.order) := by
  have hf_mem : f ∈ TauCeti.LaurentSeries.lattice K K f.order :=
    TauCeti.LaurentSeries.mem_lattice_iff.mpr fun _ hn ↦ coeff_eq_zero_of_lt_order hn
  have hfinv0 : f⁻¹ ≠ 0 := inv_ne_zero hf
  have hord_inv : (f⁻¹).order = -f.order := by
    have h1 : (f * f⁻¹).order = f.order + (f⁻¹).order := order_mul hf hfinv0
    rw [mul_inv_cancel₀ hf, order_one] at h1; omega
  have hfinv_mem : f⁻¹ ∈ TauCeti.LaurentSeries.lattice K K (-f.order) := by
    rw [← hord_inv]
    exact TauCeti.LaurentSeries.mem_lattice_iff.mpr fun _ hn ↦ coeff_eq_zero_of_lt_order hn
  ext g
  simp only [Submodule.mem_map, LinearMap.mulLeft_apply]
  refine ⟨fun ⟨w, hw, hwg⟩ ↦ ?_,
    fun hg ↦ ⟨f⁻¹ * g, ?_, by rw [← mul_assoc, mul_inv_cancel₀ hf, one_mul]⟩⟩
  · rw [← hwg, add_comm c f.order]
    exact TauCeti.LaurentSeries.mul_mem_lattice hf_mem hw
  · have hmem := TauCeti.LaurentSeries.mul_mem_lattice hfinv_mem hg
    rwa [show -f.order + (c + f.order) = c by omega] at hmem

/-- Multiplication on the left by any nonzero Laurent series $f \in K((X)) \setminus \{0\}$
preserves `IsSatoSubspace`. -/
theorem IsSatoSubspace.map_mulLeft {f : K⸨X⸩} (hf : f ≠ 0) {W : Submodule K K⸨X⸩}
    (hW : IsSatoSubspace W) :
    IsSatoSubspace (W.map (LinearMap.mulLeft K f)) := by
  obtain ⟨a, b, hab, hb, ha⟩ := hW
  exact ⟨a + f.order, b + f.order, by omega,
    map_mulLeft_lattice hf b ▸ Submodule.map_mono hb,
    map_mulLeft_lattice hf a ▸ Submodule.map_mono ha⟩

namespace SatoGrassmannian

/-- Laurent multiplication shift $f \cdot W = \{f w \mid w \in W\} \in \mathrm{Gr}(K)$ for
$f \in K((X)) \setminus \{0\}$ and $W \in \mathrm{Gr}(K)$. -/
noncomputable def mulShift {f : K⸨X⸩} (hf : f ≠ 0) (W : SatoGrassmannian K) :
    SatoGrassmannian K where
  toSubmodule := W.toSubmodule.map (LinearMap.mulLeft K f)
  isSatoSubspace := W.isSatoSubspace.map_mulLeft hf

/-- The underlying submodule of `W.mulShift hf` is the image of `W` under left multiplication by
`f`. -/
@[simp, grind =] theorem toSubmodule_mulShift {f : K⸨X⸩} (hf : f ≠ 0) (W : SatoGrassmannian K) :
    (W.mulShift hf).toSubmodule = W.toSubmodule.map (LinearMap.mulLeft K f) := rfl

/-- A Laurent series `g` belongs to `W.mulShift hf` iff `g = f * w` for some `w ∈ W`. -/
@[simp, grind =] theorem mem_mulShift_iff {f : K⸨X⸩} (hf : f ≠ 0) {W : SatoGrassmannian K}
    {g : K⸨X⸩} : g ∈ W.mulShift hf ↔ ∃ w ∈ W, f * w = g := by
  simp only [← mem_toSubmodule, toSubmodule_mulShift, Submodule.mem_map, LinearMap.mulLeft_apply]

/-- Left multiplication by a nonzero Laurent series `f` shifts the lattice $U_a$ to
$U_{a + \mathrm{ord}_{\mathbb{Z}}(f)}$. -/
@[simp, grind =] theorem mulShift_ofLattice {f : K⸨X⸩} (hf : f ≠ 0) (a : ℤ) :
    (ofLattice K a).mulShift hf = ofLattice K (a + f.order) := by
  ext1
  rw [toSubmodule_mulShift, toSubmodule_ofLattice, toSubmodule_ofLattice, map_mulLeft_lattice hf]

/-- Left multiplication by `1` acts trivially on `SatoGrassmannian K`. -/
@[simp, grind =] theorem mulShift_one (W : SatoGrassmannian K) :
    W.mulShift (one_ne_zero : (1 : K⸨X⸩) ≠ 0) = W := by
  ext1; rw [toSubmodule_mulShift, LinearMap.mulLeft_one, Submodule.map_id]

/-- Associativity `(f * g) · W = f · (g · W)` of Laurent multiplication shifts on `Gr(K)`. -/
theorem mulShift_mul {f g : K⸨X⸩} (hf : f ≠ 0) (hg : g ≠ 0) (W : SatoGrassmannian K) :
    W.mulShift (mul_ne_zero hf hg) = (W.mulShift hg).mulShift hf := by
  ext1
  rw [toSubmodule_mulShift, toSubmodule_mulShift, toSubmodule_mulShift, LinearMap.mulLeft_mul,
    Submodule.map_comp]

/-- **Laurent multiplication shift index formula**: for every $f \in K((X)) \setminus \{0\}$ and
$W \in \mathrm{Gr}(K)$, $\mathrm{ind}(f \cdot W) = \mathrm{ind}(W) - \mathrm{ord}_{\mathbb{Z}}(f)$.
-/
theorem index_mulShift {f : K⸨X⸩} (hf : f ≠ 0) (W : SatoGrassmannian K) :
    (W.mulShift hf).index = W.index - f.order := by
  obtain ⟨_, b, -, hb, -⟩ := W.isSatoSubspace
  have hb_shift : TauCeti.LaurentSeries.lattice K K (b + f.order) ≤
      (W.mulShift hf).toSubmodule := by
    rw [toSubmodule_mulShift, ← map_mulLeft_lattice hf b]
    exact Submodule.map_mono hb
  rw [index_eq_finrank_quotient_sub (W.mulShift hf) hb_shift, index_eq_finrank_quotient_sub W hb]
  let e : K⸨X⸩ ≃ₗ[K] K⸨X⸩ := mulLeftLinearEquiv hf
  let eW : W.toSubmodule ≃ₗ[K] (W.mulShift hf).toSubmodule := e.submoduleMap W.toSubmodule
  have hmap : Submodule.map eW.toLinearMap
      ((TauCeti.LaurentSeries.lattice K K b).comap W.toSubmodule.subtype) =
      (TauCeti.LaurentSeries.lattice K K (b + f.order)).comap
        (W.mulShift hf).toSubmodule.subtype := by
    rw [← map_mulLeft_lattice hf b]; ext y
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mulLeft_apply]
    refine ⟨fun ⟨⟨w, _⟩, hwb, hwy⟩ ↦ ⟨w, hwb, congrArg Subtype.val hwy⟩,
      fun ⟨w, hwb, hwy⟩ ↦ ?_⟩
    have hw_eq : w = e.symm y.val := e.injective (by rw [e.apply_symm_apply]; exact hwy)
    rcases y.property with ⟨w', hw'W, hw'y⟩
    have heq : e.symm y.val = w' := e.injective (by rw [e.apply_symm_apply]; exact hw'y.symm)
    exact ⟨⟨e.symm y.val, heq ▸ hw'W⟩, hw_eq ▸ hwb, Subtype.ext (e.apply_symm_apply y.val)⟩
  rw [(Submodule.Quotient.equiv _ _ eW hmap).finrank_eq]; omega

end SatoGrassmannian

end MulShift

section Orthogonal

variable {K : Type*} [Field K]

private lemma orthogonal_sandwich_and_finrank {W : Submodule K K⸨X⸩} {a b : ℤ}
    (hb : TauCeti.LaurentSeries.lattice K K b ≤ W)
    (ha : W ≤ TauCeti.LaurentSeries.lattice K K a) :
    let Wp := (TauCeti.LaurentSeries.residueForm K).orthogonal W
    TauCeti.LaurentSeries.lattice K K (-a) ≤ Wp ∧
      Wp ≤ TauCeti.LaurentSeries.lattice K K (-b) ∧
      Module.finrank K (W ⧸ (TauCeti.LaurentSeries.lattice K K b).comap W.subtype) +
        Module.finrank K (Wp ⧸ (TauCeti.LaurentSeries.lattice K K (-a)).comap Wp.subtype) =
        (b - a).toNat := by
  intro Wp
  have hWp_low : TauCeti.LaurentSeries.lattice K K (-a) ≤ Wp := by
    rw [← TauCeti.LaurentSeries.residueForm_orthogonal_lattice (R := K) a]
    exact LinearMap.BilinForm.orthogonal_le ha
  have hWp_high : Wp ≤ TauCeti.LaurentSeries.lattice K K (-b) := by
    have h := LinearMap.BilinForm.orthogonal_le (B := TauCeti.LaurentSeries.residueForm K) hb
    rwa [TauCeti.LaurentSeries.residueForm_orthogonal_lattice] at h
  refine ⟨hWp_low, hWp_high, ?_⟩
  let Q₁ := TauCeti.LaurentSeries.latticeQuotient K K a b
  let Q₂ := TauCeti.LaurentSeries.latticeQuotient K K (-b) (-a)
  let p := TauCeti.LaurentSeries.residueFormQuotientPairing K a b
  let S₁ : Submodule K Q₁ :=
    (W.comap (TauCeti.LaurentSeries.lattice K K a).subtype).map (Submodule.mkQ _)
  let S₂ : Submodule K Q₂ :=
    (Wp.comap (TauCeti.LaurentSeries.lattice K K (-b)).subtype).map (Submodule.mkQ _)
  let φ : Q₂ →ₗ[K] Module.Dual K S₁ := S₁.subtype.dualMap.comp p.flip
  have hφ_surj : Function.Surjective φ :=
    (LinearMap.dualMap_surjective_of_injective S₁.injective_subtype).comp
      (LinearMap.IsPerfPair.bijective_right p).surjective
  have hφ_ker : LinearMap.ker φ = S₂ := by
    ext q; obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker]
    refine ⟨fun h ↦ ?_, fun hS₂ ↦ ?_⟩
    · have hgWp : g ∈ Wp := by
        rw [LinearMap.BilinForm.mem_orthogonal_iff]; intro w hw
        have hw_mem : (Submodule.Quotient.mk ⟨w, ha hw⟩ : Q₁) ∈ S₁ := ⟨⟨w, ha hw⟩, hw, rfl⟩
        have h0 := LinearMap.congr_fun h ⟨Submodule.Quotient.mk ⟨w, ha hw⟩, hw_mem⟩
        change p (Submodule.Quotient.mk ⟨w, ha hw⟩) (Submodule.Quotient.mk ⟨g, hg⟩) = 0 at h0
        rwa [TauCeti.LaurentSeries.residueFormQuotientPairing_mk_mk] at h0
      exact ⟨⟨g, hg⟩, hgWp, rfl⟩
    · rcases hS₂ with ⟨⟨g', hg'⟩, hg'W, hmk⟩
      change (Submodule.Quotient.mk ⟨g', hg'⟩ : Q₂) = Submodule.Quotient.mk ⟨g, hg⟩ at hmk
      rw [Submodule.Quotient.eq, Submodule.mem_comap] at hmk
      have hsub : g - g' ∈ TauCeti.LaurentSeries.lattice K K (-a) := by
        have hmk' : g' - g ∈ TauCeti.LaurentSeries.lattice K K (-a) := hmk
        simpa only [neg_sub] using (TauCeti.LaurentSeries.lattice K K (-a)).neg_mem hmk'
      have hgW : g ∈ Wp := by rw [← sub_add_cancel g g']; exact Wp.add_mem (hWp_low hsub) hg'W
      ext ⟨x, hx⟩; obtain ⟨⟨w, hw_a⟩, hwW, rfl⟩ := hx
      change p (Submodule.Quotient.mk ⟨w, hw_a⟩) (Submodule.Quotient.mk ⟨g, hg⟩) = 0
      rw [TauCeti.LaurentSeries.residueFormQuotientPairing_mk_mk]; exact hgW w hwW
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Subspace.dual_finrank_eq, hφ_ker,
    TauCeti.LaurentSeries.finrank_latticeQuotient, Module.finrank_self, mul_one,
    show -a - -b = b - a by omega] at hrn
  rw [finrank_quotient_comap_eq_finrank_map_mkQ ha,
    finrank_quotient_comap_eq_finrank_map_mkQ hWp_high, hrn]

/-- Taking the orthogonal complement under `TauCeti.LaurentSeries.residueForm` preserves
`IsSatoSubspace`. -/
theorem IsSatoSubspace.orthogonal {W : Submodule K K⸨X⸩} (hW : IsSatoSubspace W) :
    IsSatoSubspace ((TauCeti.LaurentSeries.residueForm K).orthogonal W) := by
  obtain ⟨a, b, hab, hb, ha⟩ := hW
  obtain ⟨hlow, hhigh, -⟩ := orthogonal_sandwich_and_finrank hb ha
  exact ⟨-b, -a, by omega, hlow, hhigh⟩

namespace SatoGrassmannian

/-- The residue-form orthogonal complement $W^\perp \in \mathrm{Gr}(K)$ of $W \in \mathrm{Gr}(K)$.
-/
noncomputable def orthogonal (W : SatoGrassmannian K) : SatoGrassmannian K where
  toSubmodule := (TauCeti.LaurentSeries.residueForm K).orthogonal W.toSubmodule
  isSatoSubspace := W.isSatoSubspace.orthogonal

/-- The underlying submodule of `W.orthogonal` is the residue-form orthogonal complement of
`W.toSubmodule`. -/
@[simp, grind =] theorem toSubmodule_orthogonal (W : SatoGrassmannian K) :
    W.orthogonal.toSubmodule =
      (TauCeti.LaurentSeries.residueForm K).orthogonal W.toSubmodule := rfl

/-- A Laurent series `g` lies in `W.orthogonal` iff `residueForm K w g = 0` for all `w ∈ W`. -/
@[simp, grind =] theorem mem_orthogonal_iff {W : SatoGrassmannian K} {g : K⸨X⸩} :
    g ∈ W.orthogonal ↔ ∀ w ∈ W, TauCeti.LaurentSeries.residueForm K w g = 0 := Iff.rfl

/-- The residue-form orthogonal complement of the shifted lattice $U_a$ is $U_{-a}$. -/
@[simp, grind =] theorem orthogonal_ofLattice (a : ℤ) :
    (ofLattice K a).orthogonal = ofLattice K (-a) := by
  ext1
  rw [toSubmodule_orthogonal, toSubmodule_ofLattice, toSubmodule_ofLattice,
    TauCeti.LaurentSeries.residueForm_orthogonal_lattice]

/-- The basepoint $U_0 = K\llbracket X \rrbracket$ is self-orthogonal under `residueForm`. -/
@[simp, grind =] theorem orthogonal_basePoint : (basePoint K).orthogonal = basePoint K := by
  rw [basePoint_def, orthogonal_ofLattice, neg_zero]

/-- **Residue-form orthogonal index formula**: $\mathrm{ind}(W^\perp) = -\mathrm{ind}(W)$ for every
$W \in \mathrm{Gr}(K)$. -/
@[simp, grind =] theorem index_orthogonal (W : SatoGrassmannian K) :
    W.orthogonal.index = -W.index := by
  obtain ⟨a, b, hab, hb, ha⟩ := W.isSatoSubspace
  obtain ⟨hWp_low, -, hsum⟩ := orthogonal_sandwich_and_finrank hb ha
  rw [index_eq_finrank_quotient_sub W hb, index_eq_finrank_quotient_sub W.orthogonal hWp_low]
  have hsumZ : ((Module.finrank K
        (W.toSubmodule ⧸ (TauCeti.LaurentSeries.lattice K K b).comap W.toSubmodule.subtype) +
      Module.finrank K
        (W.orthogonal.toSubmodule ⧸
          (TauCeti.LaurentSeries.lattice K K (-a)).comap
            W.orthogonal.toSubmodule.subtype) : ℕ) : ℤ) = b - a := by
    rw [toSubmodule_orthogonal, hsum, Int.toNat_of_nonneg (by omega)]
  rw [Nat.cast_add] at hsumZ; omega

/-- **Double-orthogonal involution** $(W^\perp)^\perp = W$ on `SatoGrassmannian K`. -/
@[simp, grind =] theorem orthogonal_orthogonal (W : SatoGrassmannian K) :
    W.orthogonal.orthogonal = W := by
  ext1
  let Wpp := W.orthogonal.orthogonal
  have hle : W.toSubmodule ≤ Wpp.toSubmodule :=
    LinearMap.BilinForm.le_orthogonal_orthogonal
      (TauCeti.LaurentSeries.residueForm_isSymm (R := K)).isRefl
  have hrel : relDim Wpp.toSubmodule W.toSubmodule = 0 := by
    rw [relDim_eq_index_sub_index, index_orthogonal, index_orthogonal, neg_neg, sub_self]
  have hinf : Wpp.toSubmodule ⊓ W.toSubmodule = W.toSubmodule := inf_eq_right.mpr hle
  rw [relDim_def, hinf, finrank_quotient_comap_eq_zero_of_le le_rfl] at hrel
  have hzero : Module.finrank K (Wpp.toSubmodule ⧸ W.toSubmodule.comap Wpp.toSubmodule.subtype) =
      0 := by omega
  have hfin : FiniteDimensional K
      (Wpp.toSubmodule ⧸ W.toSubmodule.comap Wpp.toSubmodule.subtype) := by
    have h1 := (Wpp.isCommensurable W).1; rwa [hinf] at h1
  have hsub : Subsingleton (Wpp.toSubmodule ⧸ W.toSubmodule.comap Wpp.toSubmodule.subtype) :=
    Module.finrank_zero_iff.mp hzero
  exact le_antisymm
    (Submodule.comap_subtype_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hsub)) hle

variable (K) in
/-- Bundled involutive equivalence `SatoGrassmannian K ≃ SatoGrassmannian K` given by the
residue-form orthogonal complement $W \mapsto W^\perp$. -/
noncomputable def orthogonalEquiv : SatoGrassmannian K ≃ SatoGrassmannian K where
  toFun := orthogonal
  invFun := orthogonal
  left_inv := orthogonal_orthogonal
  right_inv := orthogonal_orthogonal

/-- Definitional unfolding of `orthogonalEquiv K` as `orthogonal`. -/
lemma orthogonalEquiv_def : (orthogonalEquiv K : SatoGrassmannian K → _) = orthogonal := rfl

/-- Evaluating `orthogonalEquiv K` at `W` yields `W.orthogonal`. -/
@[simp, grind =] theorem orthogonalEquiv_apply (W : SatoGrassmannian K) :
    orthogonalEquiv K W = W.orthogonal := rfl

/-- `orthogonalEquiv K` is its own inverse. -/
@[simp, grind =] theorem orthogonalEquiv_symm : (orthogonalEquiv K).symm = orthogonalEquiv K := rfl

end SatoGrassmannian

end Orthogonal

end LaurentSeries
