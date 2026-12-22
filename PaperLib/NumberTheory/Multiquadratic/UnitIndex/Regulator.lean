module

public import PaperLib.NumberTheory.Multiquadratic.UnitIndex.Defs
public import Mathlib.NumberTheory.NumberField.Units.Regulator

import Mathlib.GroupTheory.IndexNSmul
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import TauCeti.NumberTheory.Multiquadratic.Galois.Kummer
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Finiteness, Universal $2$-Power Divisibility, and Walsh–Hadamard Regulator Identities

For a multiquadratic number field $K / \mathbb{Q}$ of degree $2^n$ ($n \ge 1$), this module
proves that `subfieldUnitSubgroup K` and `subfieldUnitSubgroup K ⊔ NumberField.Units.torsion K`
have finite index in $\mathcal{O}_K^\times$, establishes the universal $2$-power divisibility
$Q(K) \mid 2^{(n - 1) r(K)}$ together with the extremal-index characterization
`unitIndex_dvd_and_eq_iff_pow_mem`, and proves the Walsh–Hadamard regulator identities
$Q(K) R(K) = 2^{n(2^{n - 1} - 1)} \prod_{F \in \mathcal{Q}(K)} R(F)$ (totally real) and
$Q(K) R(K) = 2^{2^{n - 1} + (n - 1) 2^{n - 2} - n} \prod_{F \in \mathcal{Q}(K)} R(F)$
(totally complex).

## Main declarations

- `TauCeti.Multiquadratic.unitIndex_dvd_and_eq_iff_pow_mem`: divisibility $Q(K) \mid m^{r(K)}$
  and extremal-index $m$-th-power characterization when every $u \in \mathcal{O}_K^\times$ satisfies
  $u^m \in E_{\mathrm{sub}}(K) \cdot \mu(K)$.
- `TauCeti.Multiquadratic.unitIndex_dvd_two_pow_mul_rank`,
  `TauCeti.Multiquadratic.unitIndex_pos`,
  `TauCeti.Multiquadratic.finiteIndex_subfieldUnitSubgroup_sup_torsion`,
  `TauCeti.Multiquadratic.finiteIndex_subfieldUnitSubgroup`,
  `TauCeti.Multiquadratic.fullUnitIndex_pos`: universal $2$-power divisibility
  $Q(K) \mid 2^{(n - 1) r(K)}$ and finite-index / positivity results for $E_{\mathrm{sub}}(K)$.
- `TauCeti.Multiquadratic.unitIndex_mul_regulator_of_isTotallyReal`,
  `TauCeti.Multiquadratic.unitIndex_mul_regulator_of_isTotallyComplex`: Walsh–Hadamard regulator
  identities in totally real and totally complex signatures.
-/

public section

open IntermediateField Module NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField Matrix

namespace TauCeti.Multiquadratic

/-! ### Finiteness, $2$-power divisibility, and Walsh–Hadamard regulator identities -/

section FinitenessAndRegulator

private noncomputable def unitsFreeProj (K : Type*) [Field K] [NumberField K] :
    (𝓞 K)ˣ →* Multiplicative (Fin (rank K) → ℤ) :=
  (MonoidHom.snd (torsion K) (Multiplicative (Fin (rank K) → ℤ))).comp
    (unitsMulEquivTorsionProdMultiplicative K).toMonoidHom

private lemma unitsFreeProj_surjective (K : Type*) [Field K] [NumberField K] :
    Function.Surjective (unitsFreeProj K) :=
  Prod.snd_surjective.comp (unitsMulEquivTorsionProdMultiplicative K).surjective

private lemma ker_unitsFreeProj (K : Type*) [Field K] [NumberField K] :
    (unitsFreeProj K).ker = torsion K := by
  ext u; rw [MonoidHom.mem_ker]
  obtain ⟨⟨ζ, e⟩, rfl⟩ := (unitsMulEquivTorsionProdMultiplicative K).symm.surjective u
  change (unitsMulEquivTorsionProdMultiplicative K
    ((unitsMulEquivTorsionProdMultiplicative K).symm (ζ, e))).2 = 1 ↔ _
  rw [MulEquiv.apply_symm_apply, unitsMulEquivTorsionProdMultiplicative_symm_apply]
  refine ⟨fun he1 ↦ by change e = 1 at he1; rw [he1]; simp, fun hmem ↦ ?_⟩
  have hprod : ∏ i, fundSystem K i ^ Multiplicative.toAdd e i ∈ torsion K := by
    simpa [mul_assoc] using (torsion K).mul_mem ((torsion K).inv_mem ζ.property) hmem
  exact Multiplicative.toAdd.injective
    (NumberField.Units.prod_fundSystem_zpow_mem_torsion_iff.mp hprod)

/-- If every unit $u \in \mathcal{O}_K^\times$ satisfies $u^m \in E_{\mathrm{sub}}(K) \cdot \mu(K)$
for a positive integer $m$, then $Q(K) \mid m^{r(K)}$; moreover, equality $Q(K) = m^{r(K)}$ implies
that every $w \in E_{\mathrm{sub}}(K)$ factors as $\zeta \eta^m$ for some
$\eta \in \mathcal{O}_K^\times$ and $\zeta \in \mu(K)$. -/
theorem unitIndex_dvd_and_eq_iff_pow_mem {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {m : ℕ} (hm : 0 < m)
    (hpow : ∀ u : (𝓞 K)ˣ, u ^ m ∈ subfieldUnitSubgroup K ⊔ torsion K) :
    unitIndex K ∣ m ^ rank K ∧ (unitIndex K = m ^ rank K →
      ∀ w ∈ subfieldUnitSubgroup K, ∃ (η : (𝓞 K)ˣ) (ζ : torsion K), w = ζ.val * η ^ m) := by
  classical
  set E_sup := subfieldUnitSubgroup K ⊔ torsion K
  have hidx_map : (E_sup.map (unitsFreeProj K)).index = unitIndex K := by
    have h := Subgroup.index_map E_sup (unitsFreeProj K)
    rw [MonoidHom.range_eq_top.mpr (unitsFreeProj_surjective K), Subgroup.index_top, mul_one,
      ker_unitsFreeProj K, sup_of_le_left le_sup_right] at h
    exact h.trans (unitIndex_def K).symm
  let A : AddSubgroup (Fin (rank K) → ℤ) := (E_sup.map (unitsFreeProj K)).toAddSubgroup
  have hidx_A : A.index = unitIndex K := Subgroup.index_toAddSubgroup.trans hidx_map
  have hm_idx : (nsmulAddMonoidHom (α := Fin (rank K) → ℤ) m).range.index = m ^ rank K := by
    rw [AddSubgroup.index_range_nsmul, Module.finrank_pi, Fintype.card_fin]
  have hrange_le : (nsmulAddMonoidHom (α := Fin (rank K) → ℤ) m).range ≤ A := by
    rintro x ⟨y, rfl⟩; obtain ⟨u, hu⟩ := unitsFreeProj_surjective K (Multiplicative.ofAdd y)
    rw [show y = Multiplicative.toAdd (unitsFreeProj K u) by rw [hu, toAdd_ofAdd]]
    change m • Multiplicative.toAdd (unitsFreeProj K u) ∈
      (E_sup.map (unitsFreeProj K)).toAddSubgroup
    rw [← toAdd_pow, ← map_pow]; exact ⟨u ^ m, hpow u, rfl⟩
  have hrel := AddSubgroup.relIndex_mul_index hrange_le
  rw [hm_idx, hidx_A] at hrel
  refine ⟨⟨(nsmulAddMonoidHom (α := Fin (rank K) → ℤ) m).range.relIndex A,
      by rw [mul_comm]; exact hrel.symm⟩, fun heq w hw ↦ ?_⟩
  rw [heq] at hrel
  have hm_pos : 0 < m ^ rank K := pow_pos hm (rank K)
  have hA_eq : (nsmulAddMonoidHom (α := Fin (rank K) → ℤ) m).range = A :=
    le_antisymm hrange_le (AddSubgroup.relIndex_eq_one.mp (by nlinarith))
  have hwA : Multiplicative.toAdd (unitsFreeProj K w) ∈ A := ⟨w, Subgroup.mem_sup_left hw, rfl⟩
  rw [← hA_eq] at hwA; obtain ⟨y, hy⟩ := hwA
  obtain ⟨η, hη⟩ := unitsFreeProj_surjective K (Multiplicative.ofAdd y)
  rw [show y = Multiplicative.toAdd (unitsFreeProj K η) by rw [hη, toAdd_ofAdd]] at hy
  change m • Multiplicative.toAdd (unitsFreeProj K η) =
    Multiplicative.toAdd (unitsFreeProj K w) at hy
  rw [← toAdd_pow, ← map_pow] at hy
  have hmem_tors : w * (η ^ m)⁻¹ ∈ torsion K := by
    rw [← ker_unitsFreeProj K, MonoidHom.mem_ker, map_mul, map_inv,
      Multiplicative.toAdd.injective hy.symm, mul_inv_cancel]
  exact ⟨η, ⟨w * (η ^ m)⁻¹, hmem_tors⟩, by simp⟩

/-- **Universal $2$-power divisibility:** $Q(K) \mid 2^{(n - 1) r(K)}$ for $[K : \mathbb{Q}] = 2^n$
($n \ge 1$). -/
theorem unitIndex_dvd_two_pow_mul_rank {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) {n : ℕ} (hn : 1 ≤ n) (hdeg : finrank ℚ K = 2 ^ n) :
    unitIndex K ∣ 2 ^ ((n - 1) * rank K) :=
  pow_mul 2 (n - 1) (rank K) ▸ (unitIndex_dvd_and_eq_iff_pow_mem (by positivity)
    fun u ↦ Subgroup.mem_sup_left (pow_mem_subfieldUnitSubgroup hexp hn hdeg u)).1

/-- For every multiquadratic number field $K / \mathbb{Q}$, $Q(K) > 0$. -/
theorem unitIndex_pos {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) : 0 < unitIndex K := by
  obtain ⟨n, -, -, -, -, -, hfin⟩ := exists_root_adjoin_range_eq_top (K := ℚ) (L := K) hexp
  rcases n with _ | m
  · rw [unitIndex_eq_one_of_finrank_eq_one (by rw [hfin]; rfl)]; omega
  · exact Nat.pos_of_dvd_of_pos
      (unitIndex_dvd_two_pow_mul_rank hexp (by omega : 1 ≤ m + 1) hfin) (by positivity)

/-- For multiquadratic $K / \mathbb{Q}$, $E_{\mathrm{sub}}(K) \cdot \mu(K)$ has finite index. -/
theorem finiteIndex_subfieldUnitSubgroup_sup_torsion {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    (subfieldUnitSubgroup K ⊔ NumberField.Units.torsion K).FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr ((unitIndex_def K ▸ unitIndex_pos hexp).ne')

/-- For every multiquadratic $K / \mathbb{Q}$, $E_{\mathrm{sub}}(K)$ has finite index. -/
theorem finiteIndex_subfieldUnitSubgroup {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) :
    (subfieldUnitSubgroup K).FiniteIndex :=
  (NumberField.Units.finiteIndex_iff_sup_torsion_finiteIndex (subfieldUnitSubgroup K)).mpr
    (finiteIndex_subfieldUnitSubgroup_sup_torsion hexp)

/-- For every multiquadratic number field $K / \mathbb{Q}$, $Q_{\mathrm{full}}(K) > 0$. -/
theorem fullUnitIndex_pos {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2) : 0 < fullUnitIndex K :=
  fullUnitIndex_def K ▸
    Nat.pos_of_ne_zero (Subgroup.finiteIndex_iff.mp (finiteIndex_subfieldUnitSubgroup hexp))

private lemma abs_det_charMatrix_of_exponent_dvd_two {G : Type*} [Group G] [Fintype G]
    (hexp : Monoid.exponent G ∣ 2) {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card G = 2 ^ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (eχ : ι ≃ (G →* ℂˣ)) (eg : ι ≃ G)
    (s : ι → ℝ) (hs : ∀ i, |s i| = 1) :
    |(Matrix.of fun i j : ι ↦ s i * (if eχ i (eg j) = 1 then (1 : ℝ) else -1)).det| =
      (2 : ℝ) ^ (n * 2 ^ (n - 1)) := by
  classical
  set H : Matrix ι ι ℝ := Matrix.of fun i j : ι ↦ if eχ i (eg j) = 1 then (1 : ℝ) else -1
  have hfactor : (Matrix.of fun i j : ι ↦ s i * (if eχ i (eg j) = 1 then (1 : ℝ) else -1)) =
      Matrix.of fun i j : ι ↦ s i * H i j := rfl
  rw [hfactor, Matrix.det_mul_column, abs_mul,
    show |∏ i : ι, s i| = 1 by rw [Finset.abs_prod]; simp [hs], one_mul]
  have hval_cast : ∀ (χ : G →* ℂˣ) (g : G),
      ((if χ g = 1 then (1 : ℝ) else -1 : ℝ) : ℂ) = (χ g : ℂ) := fun χ g ↦ by
    rcases apply_eq_one_or_neg_one_of_exponent_dvd_two hexp χ g with h | h
    · simp [h]
    · simp [h, show (-1 : ℂˣ) ≠ 1 from fun hc ↦ by have := congrArg Units.val hc; norm_num at this]
  have hgram : H * Hᵀ = ((2 ^ n : ℕ) : ℝ) • (1 : Matrix ι ι ℝ) := by
    ext i k
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    apply Complex.ofReal_injective; push_cast
    have hsum : (∑ j : ι, ((H i j : ℂ) * (H k j : ℂ))) =
        ∑ g : G, (((eχ i * eχ k) g : ℂˣ) : ℂ) :=
      Fintype.sum_equiv eg _ _ fun j ↦ by
        simp only [H, Matrix.of_apply, hval_cast, MonoidHom.mul_apply, Units.val_mul]
    rw [show (∑ j : ι, (H i j : ℂ) * (Hᵀ j k : ℂ)) =
        ∑ j : ι, (H i j : ℂ) * (H k j : ℂ) from rfl, hsum]
    by_cases hik : i = k
    · subst hik
      have hsq : eχ i * eχ i = 1 := DFunLike.ext _ _ fun g ↦ by
        rw [MonoidHom.mul_apply, MonoidHom.one_apply, ← sq, ← map_pow,
          Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp g, map_one]
      rw [hsq]; simp [hcard]
    · have hne1 : eχ i * eχ k ≠ 1 := fun h1 ↦ hik <| eχ.injective <| DFunLike.ext _ _ fun g ↦ by
        have hsq : eχ k g * eχ k g = 1 := by
          rw [← sq, ← map_pow, Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp g, map_one]
        have hm : eχ i g * eχ k g = 1 := DFunLike.congr_fun h1 g
        calc eχ i g = eχ i g * (eχ k g * eχ k g) := by rw [hsq, mul_one]
          _ = (eχ i g * eχ k g) * eχ k g := by group
          _ = eχ k g := by rw [hm, one_mul]
      rw [ite_eq_right hik, Complex.ofReal_zero, mul_zero]
      exact sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (eχ i * eχ k)) fun hc ↦
        hne1 (DFunLike.ext _ _ fun g ↦ Units.ext (DFunLike.congr_fun hc g))
  have hdet := congrArg Matrix.det hgram
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_smul, Matrix.det_one, mul_one,
    Fintype.card_congr eg, hcard] at hdet
  have hdet_sq : H.det ^ 2 = ((2 : ℝ) ^ (n * 2 ^ (n - 1))) ^ 2 := by
    rw [hdet]; push_cast; rw [← pow_mul, ← pow_mul]; congr 1
    have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    nlinarith
  have habs := congrArg Real.sqrt hdet_sq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at habs

private lemma log_smul_place_fundSystem_of_isTotallyReal
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    (F : IntermediateField ℚ K) (hF_deg : finrank ℚ F = 2) [IsTotallyReal F]
    (w₀ : InfinitePlace K) :
    let hidx : F.fixingSubgroup.index = 2 := by
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index, hF_deg]
    ∃ (uF : (𝓞 F)ˣ) (s : ℝ), Subgroup.closure {uF} ⊔ torsion F = ⊤ ∧ |s| = 1 ∧
      ∀ σ : K ≃ₐ[ℚ] K, Real.log ((σ • w₀) (F.val (uF : F))) =
        s * (if charOfIndexTwo hidx σ = 1 then (1 : ℝ) else -1) * regulator F := by
  classical
  intro hidx
  obtain ⟨vF⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hrF : rank F = 1 :=
    NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hF_deg (IsTotallyReal.isReal vF)
  obtain ⟨uF, huF_gen⟩ := NumberField.Units.exists_closure_sup_torsion_eq_top_of_rank_eq_one hrF
  let wF₀ : InfinitePlace F := w₀.comap F.val.toRingHom
  have hwF₀_real : wF₀.IsReal := IsTotallyReal.isReal wF₀
  have habs_reg : |Real.log (wF₀ (uF : F))| = regulator F := by
    have h := TauCeti.NumberField.Units.regulator_eq_mult_abs_log_of_rank_eq_one hrF uF huF_gen wF₀
    rw [hwF₀_real.mult_eq_one, Nat.cast_one, one_mul] at h; exact h.symm
  set s : ℝ := if 0 ≤ Real.log (wF₀ (uF : F)) then 1 else -1
  have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> simp
  have hlog_wF₀ : Real.log (wF₀ (uF : F)) = s * regulator F := by
    dsimp only [s]; split_ifs with hnonneg
    · rw [one_mul, ← habs_reg, abs_of_nonneg hnonneg]
    · rw [neg_one_mul, ← habs_reg, abs_of_neg (lt_of_not_ge hnonneg), neg_neg]
  refine ⟨uF, s, huF_gen, hs_abs, fun σ ↦ ?_⟩
  have hσ_inv : σ⁻¹ = σ := inv_eq_iff_mul_eq_one.mpr
    (sq σ ▸ Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp σ)
  have hsymm_eq : ∀ z : K, σ.symm z = σ z := fun z ↦ by change σ⁻¹ z = σ z; rw [hσ_inv]
  rw [InfinitePlace.smul_apply, hsymm_eq]
  by_cases hσ : σ ∈ F.fixingSubgroup
  · rw [(IntermediateField.mem_fixingSubgroup_iff F σ).mp hσ (F.val (uF : F)) (uF : F).property,
      show w₀ (F.val (uF : F)) = wF₀ (uF : F) from rfl,
      charOfIndexTwo_apply_of_mem hidx hσ, ite_eq_left rfl, mul_one, hlog_wF₀]
  · have hne_neg : (-1 : ℂˣ) ≠ 1 := fun hc ↦ by have := congrArg Units.val hc; norm_num at this
    rw [charOfIndexTwo_apply_of_notMem hidx hσ, ite_eq_right hne_neg, mul_neg_one]
    let wF₁ : InfinitePlace F := (σ • w₀).comap F.val.toRingHom
    have hwF₁_real : wF₁.IsReal := IsTotallyReal.isReal wF₁
    have hw_ne : wF₁ ≠ wF₀ := fun heq ↦ hσ <| (IntermediateField.mem_fixingSubgroup_iff F σ).mpr
      fun z hz ↦ by
        let y : F := ⟨z, hz⟩
        set φ₀ : F →+* ℂ := w₀.embedding.comp F.val.toRingHom
        set φ₁ : F →+* ℂ := w₀.embedding.comp (σ.toAlgHom.comp F.val).toRingHom
        have hwF₀_eq : wF₀ = InfinitePlace.mk φ₀ := by
          change w₀.comap F.val.toRingHom = _; rw [← InfinitePlace.mk_embedding w₀, comap_mk]
        have hwF₁_eq : wF₁ = InfinitePlace.mk φ₁ := by
          change (σ • w₀).comap F.val.toRingHom = _
          rw [← InfinitePlace.mk_embedding w₀, smul_mk, comap_mk]
          congr 1; ext t; exact congrArg w₀.embedding (hsymm_eq (F.val t))
        rcases InfinitePlace.mk_eq_iff.mp (hwF₁_eq ▸ hwF₀_eq ▸ heq) with hemb | hemb
        · exact w₀.embedding.injective (RingHom.congr_fun hemb y)
        · have hconj_id : ComplexEmbedding.conjugate φ₀ = φ₀ :=
            ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_mk_iff.mp (hwF₀_eq ▸ hwF₀_real))
          have hemb' : φ₁ = φ₀ := by
            rw [← ComplexEmbedding.involutive_conjugate F φ₁, hemb, hconj_id]
          exact w₀.embedding.injective (RingHom.congr_fun hemb' y)
    have hcardF : Fintype.card (InfinitePlace F) = 2 := by
      have := hrF; rw [NumberField.Units.rank] at this
      have := Fintype.card_pos (α := InfinitePlace F); omega
    have huniv : (Finset.univ : Finset (InfinitePlace F)) = {wF₁, wF₀} :=
      (Finset.eq_univ_of_card _ (by rw [Finset.card_pair hw_ne, hcardF])).symm
    have hsum := NumberField.Units.sum_mult_mul_log uF
    rw [huniv, Finset.sum_pair hw_ne, hwF₁_real.mult_eq_one, hwF₀_real.mult_eq_one,
      Nat.cast_one, one_mul, one_mul] at hsum
    have hval1 : w₀ (σ (F.val (uF : F))) = wF₁ (uF : F) := by
      change _ = (σ • w₀) (F.val (uF : F)); rw [InfinitePlace.smul_apply, hsymm_eq]
    rw [hval1]; linarith

private lemma closure_realSubfieldUnits_sup_torsion_eq
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (uF : ∀ F : {F // F ∈ (quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)}, (𝓞 F.val)ˣ)
    (huF : ∀ F, Subgroup.closure {uF F} ⊔ torsion F.val = ⊤)
    {ι : Type*} (eIdx : ι ≃ {F // F ∈ (quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)}) :
    Subgroup.closure (Set.range fun i : ι ↦ subfieldUnitHom (eIdx i).val (uF (eIdx i))) ⊔
      torsion K = subfieldUnitSubgroup K ⊔ torsion K := by
  classical
  have hrng : Set.range (fun i : ι ↦ subfieldUnitHom (eIdx i).val (uF (eIdx i))) =
      Set.range (fun F : {F // F ∈ (quadraticSubfields ℚ K).filter
        (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)} ↦
          subfieldUnitHom F.val (uF F)) := by
    ext x; simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨eIdx i, hi⟩, fun ⟨F, hF⟩ ↦ ⟨eIdx.symm F, by rwa [eIdx.apply_symm_apply]⟩⟩
  rw [hrng]; apply le_antisymm
  · refine sup_le ?_ le_sup_right; rw [Subgroup.closure_le]; rintro _ ⟨⟨F, hF⟩, rfl⟩
    exact Subgroup.mem_sup_left
      (subfieldUnitHom_mem_subfieldUnitSubgroup (Finset.mem_filter.mp hF).1 (uF ⟨F, hF⟩))
  · rw [subfieldUnitSubgroup_def]; refine sup_le (iSup₂_le fun F hF ↦ ?_) le_sup_right
    have hF_deg : finrank ℚ F = 2 := (mem_quadraticSubfields_iff F).mp hF
    have htors_map : Subgroup.map (subfieldUnitHom F) (torsion F) ≤ torsion K := by
      rintro _ ⟨ζ, hζ, rfl⟩; exact MonoidHom.isOfFinOrder _ hζ
    by_cases hpos : 0 < NumberField.discr F
    · let Fsub : {F // F ∈ (quadraticSubfields ℚ K).filter
          (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)} :=
        ⟨F, Finset.mem_filter.mpr ⟨hF, hpos⟩⟩
      rw [MonoidHom.range_eq_map, ← huF Fsub, Subgroup.map_sup, MonoidHom.map_closure,
        Set.image_singleton]
      have hmem_rng : subfieldUnitHom F (uF Fsub) ∈ Set.range (fun G : {F // F ∈
          (quadraticSubfields ℚ K).filter (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)}
            ↦ subfieldUnitHom G.val (uF G)) := ⟨Fsub, rfl⟩
      exact sup_le ((Subgroup.closure_mono (Set.singleton_subset_iff.mpr hmem_rng)).trans
        le_sup_left) (htors_map.trans le_sup_right)
    · have hne := NumberField.discr_ne_zero F
      let _ : IsTotallyComplex F :=
        (discr_neg_iff_isTotallyComplex_of_finrank_eq_two hF_deg).mp (by omega)
      rw [MonoidHom.range_eq_map, ← TauCeti.NumberField.Units.torsion_eq_top_iff_rank_eq_zero.mpr
        (NumberField.Units.rank_eq_zero_of_isTotallyComplex_of_finrank_eq_two F hF_deg)]
      exact htors_map.trans le_sup_right

private lemma finrank_mul_unitIndex_mul_regulator_of_charEquiv
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (w₀ : InfinitePlace K) {m₀ : ℝ} (hm₀_pos : 0 < m₀)
    (hmult : ∀ w : InfinitePlace K, (w.mult : ℝ) = m₀)
    {G : Type*} [Group G] [Fintype G] (hexpG : Monoid.exponent G ∣ 2)
    {k : ℕ} (hk : 1 ≤ k) (hcardG : Fintype.card G = 2 ^ k) (egPlace : G ≃ InfinitePlace K)
    (eRealChar : {F // F ∈ (quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)} ≃ {ψ : G →* ℂˣ // ψ ≠ 1})
    (hexists_uF : ∀ F : {F // F ∈ (quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)},
      ∃ (uF : (𝓞 F.val)ˣ) (s : ℝ), Subgroup.closure {uF} ⊔ torsion F.val = ⊤ ∧ |s| = 1 ∧
        ∀ g : G, Real.log ((egPlace g) (F.val.val (uF : F.val))) =
          s * (if (eRealChar F).val g = 1 then (1 : ℝ) else -1) * regulator F.val) :
    (finrank ℚ K : ℝ) * ((unitIndex K : ℝ) * regulator K) =
      m₀ ^ (2 ^ k) * (2 : ℝ) ^ (k * 2 ^ (k - 1)) * ∏ F ∈ quadraticSubfields ℚ K, regulator F := by
  classical
  let S_real : Finset (IntermediateField ℚ K) := (quadraticSubfields ℚ K).filter
    (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)
  choose uF sF huF_gen hsF_abs hlog_uF using hexists_uF
  have hcard_ne_w0 : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, NumberField.Units.rank]
  have hcard_S : Fintype.card {F // F ∈ S_real} = rank K := by
    rw [Fintype.card_congr eRealChar, ← Nat.card_eq_fintype_card,
      ← Nat.card_congr (indexTwoSubgroupEquivNontrivialChar hexpG),
      card_subgroup_index_eq_two hexpG, Nat.card_eq_fintype_card, hcardG,
      NumberField.Units.rank, ← Fintype.card_congr egPlace, hcardG]
  let eFinS : Fin (rank K) ≃ {F // F ∈ S_real} := (Fintype.equivFinOfCardEq hcard_S).symm
  let uFam : Fin (rank K) → (𝓞 K)ˣ := fun i ↦ subfieldUnitHom (eFinS i).val (uF (eFinS i))
  have hreg_div := regOfFamily_div_regulator uFam
  rw [closure_realSubfieldUnits_sup_torsion_eq uF huF_gen eFinS, ← unitIndex_def] at hreg_div
  have hreg_eq : regOfFamily uFam = (unitIndex K : ℝ) * regulator K :=
    (div_eq_iff (regulator_ne_zero K)).mp hreg_div
  let ew : {w : InfinitePlace K // w ≠ w₀} ≃ Fin (rank K) := Fintype.equivFinOfCardEq hcard_ne_w0
  have hdet_formula := finrank_mul_regOfFamily_eq_det uFam w₀ ew
  let ePlaceChar : InfinitePlace K ≃ (G →* ℂˣ) :=
    { toFun := fun i ↦ if h : i = w₀ then 1 else (eRealChar (eFinS (ew ⟨i, h⟩))).val
      invFun := fun ψ ↦ if h : ψ = 1 then w₀ else (ew.symm (eFinS.symm (eRealChar.symm ⟨ψ, h⟩))).val
      left_inv := fun i ↦ by
        by_cases hi : i = w₀; · simp [hi]
        simp only [dite_eq_right hi, dite_eq_right (eRealChar (eFinS (ew ⟨i, hi⟩))).property,
          Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun ψ ↦ by
        by_cases hψ : ψ = 1; · simp [hψ]
        simp only [dite_eq_right hψ]; set w_sub := ew.symm (eFinS.symm (eRealChar.symm ⟨ψ, hψ⟩))
        change (if h : w_sub.val = w₀ then 1 else (eRealChar (eFinS (ew ⟨w_sub.val, h⟩))).val) = ψ
        rw [dite_eq_right w_sub.property]; simp [w_sub] }
  let rowMult : InfinitePlace K → ℝ := fun i ↦
    if h : i = w₀ then m₀ else m₀ * regulator (eFinS (ew ⟨i, h⟩)).val
  let rowSign : InfinitePlace K → ℝ := fun i ↦ if h : i = w₀ then 1 else sF (eFinS (ew ⟨i, h⟩))
  have hrowSign_abs : ∀ i, |rowSign i| = 1 := fun i ↦ by
    by_cases hi : i = w₀; · simp [rowSign, hi]
    simp only [rowSign, dite_eq_right hi]; exact hsF_abs (eFinS (ew ⟨i, hi⟩))
  set M_char : Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
    Matrix.of fun i w ↦ rowSign i * (if ePlaceChar i (egPlace.symm w) = 1 then (1 : ℝ) else -1)
  have hmat_eq : (Matrix.of fun i w : InfinitePlace K ↦
      if h : i = w₀ then (w.mult : ℝ) else (w.mult : ℝ) * Real.log (w (uFam (ew ⟨i, h⟩) : K))) =
      Matrix.of fun i w : InfinitePlace K ↦ rowMult i * M_char i w := by
    ext i w; have hw_eq : egPlace (egPlace.symm w) = w := egPlace.apply_symm_apply w
    by_cases hi : i = w₀
    · subst hi; simp only [Matrix.of_apply, dite_eq_left, hmult w, rowMult, M_char, rowSign]
      rw [show ePlaceChar i = 1 from dite_eq_left rfl]; simp
    · simp only [Matrix.of_apply, dite_eq_right hi, hmult w, rowMult, M_char, rowSign]
      let Fsub := eFinS (ew ⟨i, hi⟩)
      rw [show (uFam (ew ⟨i, hi⟩) : K) = Fsub.val.val (uF Fsub : Fsub.val) from rfl,
        show ePlaceChar i = (eRealChar Fsub).val from dite_eq_right hi]
      conv_lhs => rw [← hw_eq]
      rw [hlog_uF Fsub (egPlace.symm w)]; ring
  rw [hmat_eq, Matrix.det_mul_column, abs_mul,
    abs_det_charMatrix_of_exponent_dvd_two hexpG hk hcardG ePlaceChar egPlace.symm
      rowSign hrowSign_abs, hreg_eq] at hdet_formula
  have hprod_mult : |∏ i : InfinitePlace K, rowMult i| =
      m₀ ^ (2 ^ k) * ∏ F ∈ quadraticSubfields ℚ K, regulator F := by
    have hsplit : ∏ i : InfinitePlace K, rowMult i = (∏ _ : InfinitePlace K, m₀) *
        ∏ i : InfinitePlace K, (if h : i = w₀ then 1 else regulator (eFinS (ew ⟨i, h⟩)).val) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only [rowMult]; split_ifs <;> ring
    rw [hsplit, Finset.prod_const, Finset.card_univ, ← Fintype.card_congr egPlace, hcardG,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ w₀), dite_eq_left rfl, one_mul]
    have hsub_prod : (∏ i ∈ Finset.univ.erase w₀,
        if h : i = w₀ then (1 : ℝ) else regulator (eFinS (ew ⟨i, h⟩)).val) =
        ∏ F : {F // F ∈ S_real}, regulator F.val := by
      rw [← Finset.prod_coe_sort (Finset.univ.erase w₀)]
      let eErase : {i : InfinitePlace K // i ∈ Finset.univ.erase w₀} ≃ {F // F ∈ S_real} :=
        (Equiv.subtypeEquivRight fun i ↦ by simp).trans (ew.trans eFinS)
      exact Fintype.prod_equiv eErase _ _ fun ⟨i, hi⟩ ↦ by
        rw [dite_eq_right (Finset.ne_of_mem_erase hi)]; rfl
    have himag_one : ∏ F ∈ S_real, regulator F = ∏ F ∈ quadraticSubfields ℚ K, regulator F := by
      rw [← Finset.prod_filter_mul_prod_filter_not (quadraticSubfields ℚ K)
        (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)]
      suffices h1 : (∏ F ∈ (quadraticSubfields ℚ K).filter
          (fun F : IntermediateField ℚ K ↦ ¬ 0 < NumberField.discr F), regulator F) = 1 by
        rw [h1, mul_one]
      refine Finset.prod_eq_one fun F hF ↦ ?_; rw [Finset.mem_filter] at hF
      have hF_deg : finrank ℚ F = 2 := (mem_quadraticSubfields_iff F).mp hF.1
      have hne := NumberField.discr_ne_zero F
      let _ : IsTotallyComplex F :=
        (discr_neg_iff_isTotallyComplex_of_finrank_eq_two hF_deg).mp (by omega)
      exact regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two F hF_deg
    have hpos_prod : 0 < m₀ ^ (2 ^ k) * ∏ F ∈ quadraticSubfields ℚ K, regulator F :=
      mul_pos (pow_pos hm₀_pos _) (Finset.prod_pos fun F _ ↦ regulator_pos F)
    rw [hsub_prod, Finset.prod_coe_sort S_real (fun F : IntermediateField ℚ K ↦ regulator F),
      himag_one, abs_of_pos hpos_prod]
  rw [hprod_mult] at hdet_formula; linear_combination hdet_formula

/-- **Walsh–Hadamard regulator identity (totally real):** $Q(K) R(K) = 2^{n(2^{n - 1} - 1)}
\prod_{F \in \mathcal{Q}(K)} R(F)$ for $[K : \mathbb{Q}] = 2^n$ ($n \ge 1$). -/
theorem unitIndex_mul_regulator_of_isTotallyReal {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyReal K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hn : 1 ≤ n) (hdeg : finrank ℚ K = 2 ^ n) :
    (unitIndex K : ℝ) * regulator K =
      (2 : ℝ) ^ (n * (2 ^ (n - 1) - 1)) * ∏ F ∈ quadraticSubfields ℚ K, regulator F := by
  classical
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  let _ : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
  have hcardG : Fintype.card (K ≃ₐ[ℚ] K) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]
  have hplaceFn_bij : Function.Bijective (fun σ : K ≃ₐ[ℚ] K ↦ σ • w₀) := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨fun w ↦ InfinitePlace.exists_smul_eq_of_comap_eq (Subsingleton.elim _ _), ?_⟩
    have h1 := IsTotallyReal.finrank K
    have h2 : Fintype.card (InfinitePlace K) = nrRealPlaces K :=
      (Fintype.card_of_bijective (f := (Subtype.val : {w : InfinitePlace K // w.IsReal} → _))
        ⟨Subtype.val_injective, fun w ↦ ⟨⟨w, IsTotallyReal.isReal w⟩, rfl⟩⟩).symm
    rw [hcardG]; omega
  let egPlace : (K ≃ₐ[ℚ] K) ≃ InfinitePlace K := Equiv.ofBijective _ hplaceFn_bij
  have hS_eq : (quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F) = quadraticSubfields ℚ K :=
    Finset.filter_eq_self.mpr ((isTotallyReal_iff_forall_discr_pos hexp).mp ‹IsTotallyReal K›)
  let eRealChar : {F // F ∈ (quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)} ≃
      {χ : (K ≃ₐ[ℚ] K) →* ℂˣ // χ ≠ 1} :=
    (Equiv.subtypeEquivRight fun F ↦ by rw [hS_eq]).trans
      (nontrivialCharEquivQuadraticSubfieldsMem hexp).symm
  have hmain := finrank_mul_unitIndex_mul_regulator_of_charEquiv w₀ (m₀ := 1) zero_lt_one
    (fun w ↦ by rw [(IsTotallyReal.isReal w).mult_eq_one, Nat.cast_one])
    hexp hn hcardG egPlace eRealChar (fun F ↦ by
      have hF_deg : finrank ℚ F.val = 2 :=
        (mem_quadraticSubfields_iff F.val).mp (Finset.mem_filter.mp F.property).1
      let _ : IsTotallyReal F.val := IsTotallyReal.of_algebra F.val K
      exact log_smul_place_fundSystem_of_isTotallyReal hexp F.val hF_deg w₀)
  rw [hdeg, Nat.cast_pow, Nat.cast_ofNat, one_pow, one_mul] at hmain
  have hpow_split : (2 : ℝ) ^ (n * 2 ^ (n - 1)) =
      (2 : ℝ) ^ n * (2 : ℝ) ^ (n * (2 ^ (n - 1) - 1)) := by
    rw [← pow_add]; congr 1
    have hge1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
    zify [hge1]; ring
  rw [hpow_split] at hmain
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0) (by linear_combination hmain)

/-- **Walsh–Hadamard regulator identity (totally complex):**
$Q(K) R(K) = 2^{2^{n - 1} + (n - 1) 2^{n - 2} - n} \prod_{F \in \mathcal{Q}(K)} R(F)$. -/
theorem unitIndex_mul_regulator_of_isTotallyComplex {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] [IsTotallyComplex K] (hexp : Monoid.exponent (K ≃ₐ[ℚ] K) ∣ 2)
    {n : ℕ} (hn : 1 ≤ n) (hdeg : finrank ℚ K = 2 ^ n) :
    (unitIndex K : ℝ) * regulator K =
      (2 : ℝ) ^ (2 ^ (n - 1) + (n - 1) * 2 ^ (n - 2) - n) *
        ∏ F ∈ quadraticSubfields ℚ K, regulator F := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hdeg2 : finrank ℚ K = 2 := by rw [hdeg]; norm_num
    obtain ⟨F, hF_eq⟩ := Finset.card_eq_one.mp (by rw [card_quadraticSubfields hexp, hdeg2])
    have hF_deg : finrank ℚ F = 2 :=
      (mem_quadraticSubfields_iff F).mp (by rw [hF_eq]; exact Finset.mem_singleton_self F)
    let _ : IsTotallyComplex F := by
      obtain ⟨F', hF'_mem, hF'_tc⟩ :=
        (isTotallyComplex_iff_exists_quadraticSubfields hexp).mp ‹IsTotallyComplex K›
      have hFF' : F' = F := Finset.mem_singleton.mp (hF_eq ▸ hF'_mem); rwa [← hFF']
    rw [unitIndex_eq_one_of_finrank_eq_two hdeg2,
      regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two K hdeg2, hF_eq, Finset.prod_singleton,
      regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two F hF_deg]; norm_num
  have := isAbelianGalois_of_exponent_dvd_two hexp
  open scoped IsMulCommutative in
  let φ₀ : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let w₀ : InfinitePlace K := InfinitePlace.mk φ₀
  obtain ⟨c, hc_ne, hc_all, hc_fix⟩ := exists_complexConj_fixingSubgroup hexp
  let N : Subgroup (K ≃ₐ[ℚ] K) := Subgroup.zpowers c
  let _ : N.Normal := Subgroup.normal_of_isMulCommutative N
  have hN_card : Nat.card N = 2 := Nat.card_zpowers c ▸
    orderOf_eq_prime (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp c) hc_ne
  set Gbar := (K ≃ₐ[ℚ] K) ⧸ N
  have hexpGbar : Monoid.exponent Gbar ∣ 2 := by
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]; intro g
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective N g
    rw [← map_pow, Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp σ, map_one]
  let _ : Fintype Gbar := Fintype.ofFinite Gbar
  have hcardGbar : Fintype.card Gbar = 2 ^ (n - 1) := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    have hmul := Subgroup.index_mul_card N
    rw [hN_card, IsGalois.card_aut_eq_finrank, hdeg] at hmul
    have h2pow : 2 ^ n = 2 ^ (n - 1) * 2 := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    omega
  have hc_smul_w0 : c • w₀ = w₀ := by
    change c • InfinitePlace.mk φ₀ = InfinitePlace.mk φ₀
    rw [InfinitePlace.smul_mk, InfinitePlace.mk_eq_iff]; right
    have hc_inv : c.symm = c := by
      ext z; change c⁻¹ z = c z
      rw [inv_eq_iff_mul_eq_one.mpr (sq c ▸ Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp c)]
    rw [hc_inv]; ext z; change star (φ₀ (c z)) = φ₀ z; rw [(hc_all φ₀).eq z, star_star]
  have hN_smul_w0 : ∀ g ∈ N, g • w₀ = w₀ := fun g hg ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hnat : ∀ m : ℕ, (c ^ m) • w₀ = w₀ := fun m ↦ by
      induction m with | zero => simp | succ m ih => rw [pow_succ', mul_smul, ih, hc_smul_w0]
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩; · exact hnat m
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_eq_iff_mul_eq_one.mpr
      (sq c ▸ Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp c)]; exact hnat m
  let placeFn : Gbar → InfinitePlace K :=
    Quotient.lift (fun σ : K ≃ₐ[ℚ] K ↦ σ • w₀) fun a b hab ↦ by
      conv_lhs => rw [← hN_smul_w0 _ (QuotientGroup.leftRel_apply.mp hab)]
      rw [← mul_smul, mul_inv_cancel_left]
  have hplaceFn_bij : Function.Bijective placeFn := by
    refine (Fintype.bijective_iff_surjective_and_card placeFn).mpr ⟨fun w ↦ ?_, ?_⟩
    · obtain ⟨σ, hσw⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k := ℚ)
        (w := w₀) (w' := w) (Subsingleton.elim _ _)
      exact ⟨QuotientGroup.mk σ, hσw⟩
    · have h1 := IsTotallyComplex.finrank K
      have h2 : Fintype.card (InfinitePlace K) = nrComplexPlaces K := by
        rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
          IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
      have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      rw [hcardGbar]; omega
  let egPlace : Gbar ≃ InfinitePlace K := Equiv.ofBijective placeFn hplaceFn_bij
  have hc_mem_iff : ∀ F ∈ quadraticSubfields ℚ K,
      0 < NumberField.discr F ↔ c ∈ F.fixingSubgroup := fun F hF ↦
    (discr_pos_iff_isTotallyReal_of_finrank_eq_two ((mem_quadraticSubfields_iff F).mp hF)).trans
      (hc_fix F)
  let eRealSub : {F // F ∈ (quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)} ≃
      {χ : (K ≃ₐ[ℚ] K) →* ℂˣ // χ ≠ 1 ∧ c ∈ χ.ker} :=
    { toFun := fun ⟨F, hF⟩ ↦
        let χ :=
          (nontrivialCharEquivQuadraticSubfieldsMem hexp).symm ⟨F, (Finset.mem_filter.mp hF).1⟩
        ⟨χ.val, χ.property, by
          have hidx : F.fixingSubgroup.index = 2 := by
            rw [← IntermediateField.finrank_eq_fixingSubgroup_index,
              (mem_quadraticSubfields_iff F).mp (Finset.mem_filter.mp hF).1]
          change c ∈ (charOfIndexTwo hidx).ker; rw [ker_charOfIndexTwo]
          exact (hc_mem_iff F (Finset.mem_filter.mp hF).1).mp (Finset.mem_filter.mp hF).2⟩
      invFun := fun ⟨χ, hχ, hcχ⟩ ↦
        let F := nontrivialCharEquivQuadraticSubfieldsMem hexp ⟨χ, hχ⟩
        ⟨F.val, Finset.mem_filter.mpr ⟨F.property, (hc_mem_iff F.val F.property).mpr (by
          change c ∈ (fixedField χ.ker).fixingSubgroup
          rwa [IntermediateField.fixingSubgroup_fixedField])⟩⟩
      left_inv := fun ⟨F, hF⟩ ↦ Subtype.ext (by simp)
      right_inv := fun ⟨χ, hχ, _⟩ ↦ Subtype.ext <| by
        have h : ((nontrivialCharEquivQuadraticSubfieldsMem hexp).symm
            (nontrivialCharEquivQuadraticSubfieldsMem hexp ⟨χ, hχ⟩)).val = χ :=
          congrArg (fun x : {ψ : (K ≃ₐ[ℚ] K) →* ℂˣ // ψ ≠ 1} ↦ x.val)
            ((nontrivialCharEquivQuadraticSubfieldsMem hexp).symm_apply_apply ⟨χ, hχ⟩)
        exact h }
  let eRealCharGbar : {F // F ∈ (quadraticSubfields ℚ K).filter
      (fun F : IntermediateField ℚ K ↦ 0 < NumberField.discr F)} ≃ {ψ : Gbar →* ℂˣ // ψ ≠ 1} :=
    eRealSub.trans
      { toFun := fun ⟨χ, hχ, hcχ⟩ ↦ ⟨QuotientGroup.lift N χ (Subgroup.zpowers_le.mpr hcχ),
          fun h1 ↦ hχ (DFunLike.ext _ _ fun σ ↦ DFunLike.congr_fun h1 (QuotientGroup.mk σ))⟩
        invFun := fun ⟨ψ, hψ⟩ ↦ ⟨ψ.comp (QuotientGroup.mk' N),
          fun h1 ↦ hψ (DFunLike.ext _ _ fun g ↦ by
            obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective N g; exact DFunLike.congr_fun h1 σ),
          by rw [MonoidHom.mem_ker]; change ψ (QuotientGroup.mk c) = 1
             rw [(QuotientGroup.eq_one_iff c).mpr (Subgroup.mem_zpowers c), map_one]⟩
        left_inv := fun ⟨χ, _, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
        right_inv := fun ⟨ψ, _⟩ ↦ Subtype.ext <| DFunLike.ext _ _ fun g ↦ by
          obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective N g; rfl }
  have hmain := finrank_mul_unitIndex_mul_regulator_of_charEquiv w₀ (m₀ := 2) zero_lt_two
    (fun w ↦ by rw [(IsTotallyComplex.isComplex w).mult_eq_two, Nat.cast_ofNat])
    hexpGbar (by omega : 1 ≤ n - 1) hcardGbar egPlace eRealCharGbar (fun F ↦ by
      have hF_deg : finrank ℚ F.val = 2 :=
        (mem_quadraticSubfields_iff F.val).mp (Finset.mem_filter.mp F.property).1
      let _ : IsTotallyReal F.val :=
        (discr_pos_iff_isTotallyReal_of_finrank_eq_two hF_deg).mp
            (Finset.mem_filter.mp F.property).2
      obtain ⟨uF, s, huF_gen, hs_abs, hlog⟩ :=
        log_smul_place_fundSystem_of_isTotallyReal hexp F.val hF_deg w₀
      refine ⟨uF, s, huF_gen, hs_abs, fun g ↦ ?_⟩
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective N g; exact hlog σ)
  rw [hdeg, Nat.cast_pow, Nat.cast_ofNat, show n - 1 - 1 = n - 2 from rfl] at hmain
  have : 2 ≤ 2 ^ (n - 1) := Nat.le_self_pow (by omega) 2
  have : n - 1 ≤ (n - 1) * 2 ^ (n - 2) := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
  have hmul2 : (2 : ℝ) ^ (2 ^ (n - 1)) * (2 : ℝ) ^ ((n - 1) * 2 ^ (n - 2)) =
      (2 : ℝ) ^ n * (2 : ℝ) ^ (2 ^ (n - 1) + (n - 1) * 2 ^ (n - 2) - n) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [mul_assoc, ← mul_assoc ((2 : ℝ) ^ (2 ^ (n - 1))), hmul2, mul_assoc] at hmain
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ n ≠ 0) (by linear_combination hmain)

end FinitenessAndRegulator

end TauCeti.Multiquadratic
