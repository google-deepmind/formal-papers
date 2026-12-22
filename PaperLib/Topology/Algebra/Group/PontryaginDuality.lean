module

public import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
public import PaperLib.Topology.Algebra.Group.VectorSplitting
public import TauCeti.Topology.Algebra.PontryaginDual

import Mathlib.NumberTheory.Real.Irrational
import PaperLib.Topology.Algebra.Group.BohrTopology
import TauCeti.Topology.Circle.AddCircle
import TauCeti.Topology.Compactness.LocallyCompact

/-!
# The Pontryagin–van Kampen Duality Theorem for Locally Compact Abelian Groups

Combining compact-discrete Pontryagin reflexivity and finite-product duality
(`CompactDiscreteDuality`), the Pontryagin–van Kampen vector splitting theorem (`VectorSplitting`),
topological self-duality of $\mathbb{R}$ and $\mathbb{R}^n$, Pontryagin annihilators and
quotient-annihilator duality (`TauCeti.Topology.Algebra.PontryaginDual`), and open-annihilator
duality for locally compact abelian groups possessing a compact open subgroup, this file proves the
full **Pontryagin–van Kampen Duality Theorem** for arbitrary locally compact Hausdorff abelian
topological groups $G$: the canonical bidual evaluation homomorphism
$\mathrm{ev}_G : G \to \widehat{\widehat{G}}$ is a topological group isomorphism. From biduality we
deduce character separation on all locally compact Hausdorff abelian groups, the double annihilator
theorem $S^{\perp\perp} = S$, closed-subgroup character extension, and subgroup-quotient duality
$\widehat{S} \simeq \widehat{G} / S^\perp$.

## Main declarations

* `PontryaginDual.realCharacterHom`, `PontryaginDual.realMulEquiv`,
  `PontryaginDual.isHomeomorph_bidualEvalHom_multiplicative_real`,
  `PontryaginDual.piRealMulEquiv`,
  `PontryaginDual.isHomeomorph_bidualEvalHom_multiplicative_pi_real`: self-duality
  $\mathbb{R} \simeq \widehat{\mathbb{R}}$ and $\mathbb{R}^n \simeq \widehat{\mathbb{R}^n}$ via
  $(\xi, x) \mapsto e^{2\pi i \langle \xi, x \rangle}$.
* `Subgroup.pontryaginAnnihilator_bot`, `Subgroup.pontryaginAnnihilator_top`,
  `Subgroup.pontryaginAnnihilator_antitone`,
  `Subgroup.compactSpace_pontryaginAnnihilator_of_openSubgroup`: lattice and compactness properties
  of `Subgroup.pontryaginAnnihilator`.
* `PontryaginDual.surjective_map_subtype_of_openSubgroup`,
  `PontryaginDual.isHomeomorph_bidualEvalHom_of_compact_openSubgroup`: Pontryagin reflexivity for
  locally compact Hausdorff abelian groups possessing a compact open subgroup.
* `PontryaginDual.isHomeomorph_bidualEvalHom`, `PontryaginDual.evalEquiv`,
  `PontryaginDual.exists_apply_ne_one_of_ne_one`, `PontryaginDual.exists_apply_ne_of_ne`: the
  Pontryagin–van Kampen duality theorem $G \simeq \widehat{\widehat{G}}$ and character separation
  for all locally compact Hausdorff abelian groups.
* `PontryaginDual.forall_apply_eq_one_iff_mem_of_isClosed`,
  `PontryaginDual.forall_apply_eq_one_of_forall_mem_iff_mem_of_isClosed`,
  `Subgroup.comap_bidualEvalHom_pontryaginAnnihilator_pontryaginAnnihilator`,
  `PontryaginDual.doubleAnnihilatorEquiv`, `PontryaginDual.subgroupDualEquivQuotientAnnihilator`,
  `PontryaginDual.surjective_map_subtype_of_isClosed`,
  `PontryaginDual.exists_extension_of_isClosed`,
  `PontryaginDual.isOpenMap_map_subtype_of_isClosed`: double annihilator theorem, closed-subgroup
  character extension, and subgroup-quotient duality.
* `PontryaginDual.isHomeomorph_bidualEvalHom_real_prod_circle_prod_int`,
  `PontryaginDual.not_isHomeomorph_bidualEvalHom_of_eq_top`,
  `PontryaginDual.not_locallyCompactSpace_pontryaginDual_multiplicative_nat_arrow_real`,
  `PontryaginDual.exists_notMem_and_forall_pontryaginAnnihilator_eq_one_rat_range`: concrete
  positive and hypothesis-sharpness witnesses.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped Pointwise Topology

universe u

/-! ### Section 1: Self-Duality of $\mathbb{R}$ and $\mathbb{R}^n$ -/

namespace PontryaginDual

/-- Character `x ↦ e^{2π i ξ x}` on `Multiplicative ℝ` associated to a frequency
`ξ : Multiplicative ℝ`. -/
def realCharacterAt (ξ : Multiplicative ℝ) : PontryaginDual (Multiplicative ℝ) where
  toFun x :=
    AddCircle.toCircle
      ((Multiplicative.toAdd ξ * Multiplicative.toAdd x : ℝ) : AddCircle (1 : ℝ))
  map_one' := by simp
  map_mul' x y := by
    rw [toAdd_mul, mul_add, QuotientAddGroup.mk_add, AddCircle.toCircle_add]
  continuous_toFun :=
    AddCircle.continuous_toCircle.comp
      (continuous_quotient_mk'.comp (continuous_const.mul continuous_toAdd))

@[simp, grind =]
theorem realCharacterAt_apply (ξ x : Multiplicative ℝ) :
    realCharacterAt ξ x =
      AddCircle.toCircle
        ((Multiplicative.toAdd ξ * Multiplicative.toAdd x : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- Continuous homomorphism `Multiplicative ℝ →ₜ* PontryaginDual (Multiplicative ℝ)` sending
`ξ` to the character `x ↦ e^{2π i ξ x}`. -/
def realCharacterHom : Multiplicative ℝ →ₜ* PontryaginDual (Multiplicative ℝ) where
  toFun := realCharacterAt
  map_one' := PontryaginDual.ext fun x ↦ by simp
  map_mul' ξ₁ ξ₂ := PontryaginDual.ext fun x ↦ by
    change realCharacterAt (ξ₁ * ξ₂) x = realCharacterAt ξ₁ x * realCharacterAt ξ₂ x
    simp only [realCharacterAt_apply, toAdd_mul, add_mul, QuotientAddGroup.mk_add,
      AddCircle.toCircle_add]
  continuous_toFun :=
    ContinuousMonoidHom.continuous_of_continuous_uncurry _
      (AddCircle.continuous_toCircle.comp (continuous_quotient_mk'.comp
        ((continuous_toAdd.comp continuous_fst).mul (continuous_toAdd.comp continuous_snd))))

@[simp, grind =]
theorem realCharacterHom_apply (ξ x : Multiplicative ℝ) :
    realCharacterHom ξ x =
      AddCircle.toCircle
        ((Multiplicative.toAdd ξ * Multiplicative.toAdd x : ℝ) : AddCircle (1 : ℝ)) := rfl

lemma injective_realCharacterHom : Injective realCharacterHom := by
  rw [injective_iff_map_eq_one]
  intro ξ hξ
  suffices hr : Multiplicative.toAdd ξ = 0 from Multiplicative.toAdd.injective hr
  by_contra hne
  let r := Multiplicative.toAdd ξ
  have hval := DFunLike.congr_fun hξ (Multiplicative.ofAdd (1 / (2 * r)))
  rw [realCharacterHom_apply, toAdd_ofAdd] at hval
  have hmul : r * (1 / (2 * r)) = (1 : ℝ) / 2 := by field_simp [r, hne]
  rw [hmul, AddCircle.toCircle_half_period (one_ne_zero : (1 : ℝ) ≠ 0)] at hval
  have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) hval
  norm_num at hre

private lemma exists_real_lift_of_continuous_addMonoidHom (φ : ℝ →+ AddCircle (1 : ℝ))
    (hφ : Continuous φ) : ∃ ξ : ℝ, ∀ t : ℝ, ((ξ * t : ℝ) : AddCircle (1 : ℝ)) = φ t := by
  let L := AddCircle.openPartialHomeomorphCoe (1 : ℝ) (-1 / 2 : ℝ)
  have h0_src : (0 : ℝ) ∈ L.source := by
    simp only [L, AddCircle.openPartialHomeomorphCoe_source]; norm_num
  let J : Set (AddCircle (1 : ℝ)) := L.target ∩ L.symm ⁻¹' Set.Ioo (-1 / 4 : ℝ) (1 / 4 : ℝ)
  have hJ_open : IsOpen J :=
    L.continuousOn_symm.isOpen_inter_preimage L.open_target isOpen_Ioo
  have h0_J : (0 : AddCircle (1 : ℝ)) ∈ J := by
    have hL0 : L 0 = (0 : AddCircle (1 : ℝ)) := by
      simp [L, AddCircle.openPartialHomeomorphCoe_apply]
    refine ⟨hL0 ▸ L.map_source h0_src, ?_⟩
    change L.symm (0 : AddCircle (1 : ℝ)) ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4 : ℝ)
    rw [← hL0, L.left_inv h0_src]; norm_num
  have hJ_nhds : φ ⁻¹' J ∈ 𝓝 (0 : ℝ) :=
    hφ.continuousAt.preimage_mem_nhds (hJ_open.mem_nhds (by simpa [map_zero] using h0_J))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hJ_nhds
  have hφ_J : ∀ {t : ℝ}, |t| < δ → φ t ∈ J := fun {t} ht ↦
    hδ_sub (by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht)
  let f₀ : ℝ → ℝ := fun t ↦ L.symm (φ t)
  have hf₀_zero : f₀ 0 = 0 := by
    have hL0 : L 0 = (0 : AddCircle (1 : ℝ)) := by
      simp [L, AddCircle.openPartialHomeomorphCoe_apply]
    simpa [f₀, map_zero, ← hL0] using L.left_inv h0_src
  have hf₀_coe : ∀ {t : ℝ}, |t| < δ → ((f₀ t : ℝ) : AddCircle (1 : ℝ)) = φ t := fun ht ↦
    L.right_inv (hφ_J ht).1
  have hf₀_bound : ∀ {t : ℝ}, |t| < δ → f₀ t ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4 : ℝ) := fun ht ↦
    (hφ_J ht).2
  have hf₀_add : ∀ {s t : ℝ}, |s| < δ → |t| < δ → |s + t| < δ →
      f₀ (s + t) = f₀ s + f₀ t := fun {s t} hs ht hst ↦ by
    have hcoe : ((f₀ (s + t) : ℝ) : AddCircle (1 : ℝ)) =
        ((f₀ s + f₀ t : ℝ) : AddCircle (1 : ℝ)) := by
      rw [hf₀_coe hst, map_add, ← hf₀_coe hs, ← hf₀_coe ht, QuotientAddGroup.mk_add]
    have hmem₁ : f₀ (s + t) ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) :=
      ⟨by linarith [(hf₀_bound hst).1], by linarith [(hf₀_bound hst).2]⟩
    have hmem₂ : f₀ s + f₀ t ∈ Set.Ico (-1 / 2 : ℝ) (-1 / 2 + 1) :=
      ⟨by linarith [(hf₀_bound hs).1, (hf₀_bound ht).1],
        by linarith [(hf₀_bound hs).2, (hf₀_bound ht).2]⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hmem₁ hmem₂).mp hcoe
  have hf₀_nat : ∀ (k : ℕ) {u : ℝ}, |u| < δ → (k : ℝ) * |u| < δ →
      f₀ ((k : ℝ) * u) = (k : ℝ) * f₀ u := by
    intro k
    induction k with
    | zero => intro u _ _; simp [hf₀_zero]
    | succ k ih =>
      intro u hu hku
      have hk_lt : (k : ℝ) * |u| < δ := by
        have hle : (k : ℝ) * |u| ≤ ((k + 1 : ℕ) : ℝ) * |u| :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (abs_nonneg u)
        exact lt_of_le_of_lt hle hku
      have hku_abs : |(k : ℝ) * u| < δ := by
        rwa [abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      have hsum_abs : |(k : ℝ) * u + u| < δ := by
        have h1 : (k : ℝ) * u + u = ((k + 1 : ℕ) : ℝ) * u := by push_cast; ring
        rwa [h1, abs_mul, abs_of_nonneg (Nat.cast_nonneg (k + 1))]
      calc f₀ (((k + 1 : ℕ) : ℝ) * u)
          = f₀ ((k : ℝ) * u + u) := by congr 1; push_cast; ring
        _ = f₀ ((k : ℝ) * u) + f₀ u := hf₀_add hku_abs hu hsum_abs
        _ = (k : ℝ) * f₀ u + f₀ u := by rw [ih hu hk_lt]
        _ = ((k + 1 : ℕ) : ℝ) * f₀ u := by push_cast; ring
  have hscale : ∀ {m n : ℕ} {t : ℝ}, m ≠ 0 → n ≠ 0 → |t| < (m : ℝ) * δ → |t| < (n : ℝ) * δ →
      (m : ℝ) * f₀ (t / (m : ℝ)) = (n : ℝ) * f₀ (t / (n : ℝ)) := by
    intro m n t hm hn htm htn
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let u : ℝ := t / ((m : ℝ) * (n : ℝ))
    have hmu : (m : ℝ) * |u| < δ := by
      have heq : (m : ℝ) * |u| = |t| / (n : ℝ) := by
        rw [show u = t / ((m : ℝ) * (n : ℝ)) from rfl, abs_div, abs_mul,
          abs_of_pos hm_pos, abs_of_pos hn_pos]; field_simp [hm_pos.ne', hn_pos.ne']
      exact heq ▸ (div_lt_iff₀ hn_pos).mpr (by linarith)
    have hnu : (n : ℝ) * |u| < δ := by
      have heq : (n : ℝ) * |u| = |t| / (m : ℝ) := by
        rw [show u = t / ((m : ℝ) * (n : ℝ)) from rfl, abs_div, abs_mul,
          abs_of_pos hm_pos, abs_of_pos hn_pos]; field_simp [hm_pos.ne', hn_pos.ne']
      exact heq ▸ (div_lt_iff₀ hm_pos).mpr (by linarith)
    have hu : |u| < δ := by
      have h1 : (1 : ℝ) * |u| ≤ (m : ℝ) * |u| :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm) (abs_nonneg u)
      linarith
    have htm_eq : t / (m : ℝ) = (n : ℝ) * u := by dsimp [u]; field_simp [hm_pos.ne', hn_pos.ne']
    have htn_eq : t / (n : ℝ) = (m : ℝ) * u := by dsimp [u]; field_simp [hm_pos.ne', hn_pos.ne']
    rw [htm_eq, htn_eq, hf₀_nat n hu hnu, hf₀_nat m hu hmu]; ring
  let N : ℝ → ℕ := fun t ↦ Nat.floor (|t| / (δ / 2)) + 1
  have hN_ne : ∀ t : ℝ, N t ≠ 0 := fun _ ↦ Nat.succ_ne_zero _
  have hN_lt : ∀ t : ℝ, |t| < (N t : ℝ) * δ := fun t ↦ by
    have hfl : |t| / (δ / 2) < (N t : ℝ) := by simpa [N] using Nat.lt_floor_add_one (|t| / (δ / 2))
    have h1 : |t| < (N t : ℝ) * (δ / 2) := (div_lt_iff₀ (half_pos hδ_pos)).mp hfl
    have hN_pos : (0 : ℝ) < N t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hN_ne t))
    nlinarith
  let f : ℝ → ℝ := fun t ↦ (N t : ℝ) * f₀ (t / (N t : ℝ))
  have hf_eq : ∀ {n : ℕ} {t : ℝ}, n ≠ 0 → |t| < (n : ℝ) * δ → f t = (n : ℝ) * f₀ (t / (n : ℝ)) :=
    fun hn htn ↦ hscale (hN_ne _) hn (hN_lt _) htn
  let F : ℝ →+ ℝ :=
    { toFun := f
      map_zero' := by rw [hf_eq one_ne_zero (by simpa using hδ_pos)]; simp [hf₀_zero]
      map_add' := fun s t ↦ by
        let n : ℕ := Nat.floor ((|s| + |t|) / (δ / 2)) + 1
        have hn : n ≠ 0 := Nat.succ_ne_zero _
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hfl : (|s| + |t|) / (δ / 2) < (n : ℝ) := by
          simpa [n] using Nat.lt_floor_add_one ((|s| + |t|) / (δ / 2))
        have h1 : |s| + |t| < (n : ℝ) * (δ / 2) := (div_lt_iff₀ (half_pos hδ_pos)).mp hfl
        have hsum_lt : |s| + |t| < (n : ℝ) * δ := by nlinarith
        have hs : |s| < (n : ℝ) * δ := by linarith [abs_nonneg t]
        have ht : |t| < (n : ℝ) * δ := by linarith [abs_nonneg s]
        have hst : |s + t| < (n : ℝ) * δ := lt_of_le_of_lt (abs_add_le s t) hsum_lt
        rw [hf_eq hn hst, hf_eq hn hs, hf_eq hn ht, add_div]
        have hs' : |s / (n : ℝ)| < δ := by
          rw [abs_div, abs_of_pos hn_pos]; exact (div_lt_iff₀ hn_pos).mpr (by linarith)
        have ht' : |t / (n : ℝ)| < δ := by
          rw [abs_div, abs_of_pos hn_pos]; exact (div_lt_iff₀ hn_pos).mpr (by linarith)
        have hst' : |s / (n : ℝ) + t / (n : ℝ)| < δ := by
          rw [← add_div, abs_div, abs_of_pos hn_pos]; exact (div_lt_iff₀ hn_pos).mpr (by linarith)
        rw [hf₀_add hs' ht' hst', mul_add] }
  have hF_cont_zero : ContinuousAt F 0 := by
    have hL_cont : ContinuousAt L.symm (φ 0) :=
      L.continuousOn_symm.continuousAt (L.open_target.mem_nhds (by simpa [map_zero] using h0_J.1))
    refine (hL_cont.comp hφ.continuousAt).congr
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ_pos) fun t ht ↦ ?_)
    have hlt : |t| < ((1 : ℕ) : ℝ) * δ := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
    change f₀ t = f t; rw [hf_eq one_ne_zero hlt]; simp
  let Llin : ℝ →L[ℝ] ℝ := F.toRealLinearMap (continuous_of_continuousAt_zero F hF_cont_zero)
  refine ⟨F 1, fun t ↦ ?_⟩
  have hFt : F t = F 1 * t := by simpa [Llin, smul_eq_mul, mul_comm] using Llin.map_smul t (1 : ℝ)
  let n := N t
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hN_ne t))
  have ht_div : |t / (n : ℝ)| < δ := by
    rw [abs_div, abs_of_pos hn_pos]; exact (div_lt_iff₀ hn_pos).mpr (by linarith [hN_lt t])
  rw [← hFt]
  change ((f t : ℝ) : AddCircle (1 : ℝ)) = φ t
  rw [show f t = n • f₀ (t / (n : ℝ)) by simp [f, n, nsmul_eq_mul], QuotientAddGroup.mk_nsmul,
    hf₀_coe ht_div, ← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ t hn_pos.ne']

lemma surjective_realCharacterHom : Surjective realCharacterHom := by
  intro χ
  let eCircle := TopologicalAddGroup.unitAddCircleEquivAdditiveCircle
  let φ : ℝ →+ AddCircle (1 : ℝ) :=
    { toFun := fun t ↦ eCircle.symm (Additive.ofMul (χ (Multiplicative.ofAdd t)))
      map_zero' := by simp
      map_add' := fun s t ↦ by rw [ofAdd_add, _root_.map_mul, ofMul_mul, map_add] }
  have hφ_cont : Continuous φ :=
    eCircle.symm.continuous.comp (continuous_ofMul.comp (χ.continuous.comp continuous_ofAdd))
  obtain ⟨ξ, hξ⟩ := exists_real_lift_of_continuous_addMonoidHom φ hφ_cont
  refine ⟨Multiplicative.ofAdd ξ, PontryaginDual.ext fun x ↦ ?_⟩
  change AddCircle.toCircle ((ξ * Multiplicative.toAdd x : ℝ) : AddCircle (1 : ℝ)) = χ x
  rw [← TopologicalAddGroup.unitAddCircleEquivAdditiveCircle_apply, hξ (Multiplicative.toAdd x)]
  change Additive.toMul (eCircle (eCircle.symm (Additive.ofMul (χ _)))) = χ x
  rw [eCircle.apply_symm_apply, toMul_ofMul, ofAdd_toAdd]

lemma continuous_symm_realCharacterHom :
    Continuous (MulEquiv.ofBijective realCharacterHom
      ⟨injective_realCharacterHom, surjective_realCharacterHom⟩).symm := by
  let e := MulEquiv.ofBijective realCharacterHom
    ⟨injective_realCharacterHom, surjective_realCharacterHom⟩
  refine continuous_of_continuousAt_one e.symm ?_
  rw [ContinuousAt, _root_.map_one]
  suffices h0 : Tendsto (fun χ ↦ Multiplicative.toAdd (e.symm χ)) (𝓝 1) (𝓝 0) from
    ((continuous_ofAdd.tendsto (0 : ℝ)).comp h0).congr (fun χ ↦ ofAdd_toAdd (e.symm χ))
  refine (nhds_basis_Ioo_pos (0 : ℝ)).tendsto_right_iff.mpr ?_
  rintro ε hε
  let K : Set (Multiplicative ℝ) := Multiplicative.ofAdd '' Set.Icc (0 : ℝ) (1 / ε)
  have hK : IsCompact K := isCompact_Icc.image continuous_ofAdd
  let W : Set (PontryaginDual (Multiplicative ℝ)) :=
    {χ | Set.MapsTo χ K (Circle.centeredArc (Real.pi / 2))}
  have hW_open : IsOpen W :=
    isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo hK
      (Circle.isOpen_centeredArc (Real.pi / 2)))
  have h1W : (1 : PontryaginDual (Multiplicative ℝ)) ∈ W := fun _ _ ↦ by
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])]; simp [Real.pi_pos]
  refine Filter.eventually_of_mem (hW_open.mem_nhds h1W) fun χ hχ ↦ ?_
  let ξ : ℝ := Multiplicative.toAdd (e.symm χ)
  have hχ_eq : realCharacterHom (Multiplicative.ofAdd ξ) = χ := by
    change realCharacterHom (e.symm χ) = χ; exact e.apply_symm_apply χ
  change ξ ∈ Set.Ioo (0 - ε) (0 + ε)
  rw [zero_sub, zero_add]
  change -ε < ξ ∧ ξ < ε
  rw [← abs_lt]
  by_contra hge
  have hξ_pos : 0 < |ξ| := lt_of_lt_of_le hε (le_of_not_gt hge)
  let t₀ : ℝ := 1 / (2 * |ξ|)
  have ht₀_mem : Multiplicative.ofAdd t₀ ∈ K := ⟨t₀, ⟨by positivity,
    one_div_le_one_div_of_le hε (by linarith [le_of_not_gt hge])⟩, rfl⟩
  have hmem_arc : realCharacterHom (Multiplicative.ofAdd ξ) (Multiplicative.ofAdd t₀) ∈
      Circle.centeredArc (Real.pi / 2) := by rw [hχ_eq]; exact hχ ht₀_mem
  rw [realCharacterHom_apply, toAdd_ofAdd, toAdd_ofAdd] at hmem_arc
  have hprod : AddCircle.toCircle ((ξ * t₀ : ℝ) : AddCircle (1 : ℝ)) = -1 := by
    rcases lt_or_gt_of_ne (abs_pos.mp hξ_pos) with hneg | hpos
    · have hval : ξ * t₀ = -(1 / 2 : ℝ) := by
        dsimp [t₀]; rw [abs_of_neg hneg]; field_simp [hneg.ne]
      rw [hval, QuotientAddGroup.mk_neg, AddCircle.toCircle_neg,
        AddCircle.toCircle_half_period (one_ne_zero : (1 : ℝ) ≠ 0)]
      ext1; simp
    · have hval : ξ * t₀ = (1 : ℝ) / 2 := by
        dsimp [t₀]; rw [abs_of_pos hpos]; field_simp [hpos.ne']
      rw [hval, AddCircle.toCircle_half_period (one_ne_zero : (1 : ℝ) ≠ 0)]
  rw [hprod, Circle.mem_centeredArc (by linarith [Real.pi_pos])] at hmem_arc
  have harg : Complex.arg ((-1 : Circle) : ℂ) = Real.pi := by simp [Complex.arg_neg_one]
  rw [harg, abs_of_pos Real.pi_pos] at hmem_arc
  linarith [Real.pi_pos]

/-- **Self-duality of $\mathbb{R}$**: the topological group `Multiplicative ℝ` is canonically
isomorphic to its Pontryagin dual `PontryaginDual (Multiplicative ℝ)` via
`ξ ↦ (x ↦ e^{2π i ξ x})`. -/
def realMulEquiv : Multiplicative ℝ ≃ₜ* PontryaginDual (Multiplicative ℝ) :=
  { MulEquiv.ofBijective realCharacterHom
      ⟨injective_realCharacterHom, surjective_realCharacterHom⟩ with
    continuous_toFun := realCharacterHom.continuous
    continuous_invFun := continuous_symm_realCharacterHom }

/-- Definitional characterization of `PontryaginDual.realMulEquiv`. -/
lemma realMulEquiv_def (ξ : Multiplicative ℝ) : realMulEquiv ξ = realCharacterHom ξ := rfl

@[simp, grind =]
theorem realMulEquiv_apply (ξ x : Multiplicative ℝ) :
    realMulEquiv ξ x =
      AddCircle.toCircle
        ((Multiplicative.toAdd ξ * Multiplicative.toAdd x : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- Canonical bidual evaluation `bidualEvalHom (Multiplicative ℝ)` is a homeomorphism. -/
theorem isHomeomorph_bidualEvalHom_multiplicative_real :
    IsHomeomorph (bidualEvalHom (Multiplicative ℝ)) := by
  have hcomp : (bidualEvalHom (Multiplicative ℝ) :
      Multiplicative ℝ → PontryaginDual (PontryaginDual (Multiplicative ℝ))) =
      (congr realMulEquiv.symm).symm ∘ realMulEquiv :=
    funext fun x ↦ (congr realMulEquiv.symm).injective <| by
      rw [Function.comp_apply, ContinuousMulEquiv.apply_symm_apply]
      exact PontryaginDual.ext fun ξ ↦ by simp [mul_comm]
  rw [hcomp]
  exact (congr realMulEquiv.symm).symm.toHomeomorph.isHomeomorph.comp
    realMulEquiv.toHomeomorph.isHomeomorph

/-- Topological group isomorphism `Multiplicative (Fin n → ℝ) ≃ₜ* (Fin n → Multiplicative ℝ)`. -/
def multiplicativePiRealEquiv (n : ℕ) :
    Multiplicative (Fin n → ℝ) ≃ₜ* (Fin n → Multiplicative ℝ) where
  toFun x i := Multiplicative.ofAdd (Multiplicative.toAdd x i)
  invFun f := Multiplicative.ofAdd (fun i ↦ Multiplicative.toAdd (f i))
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl
  continuous_toFun :=
    continuous_pi fun i ↦ continuous_ofAdd.comp ((continuous_apply i).comp continuous_toAdd)
  continuous_invFun :=
    continuous_ofAdd.comp (continuous_pi fun i ↦ continuous_toAdd.comp (continuous_apply i))

/-- **Self-duality of $\mathbb{R}^n$**: for every `n : ℕ`, `Multiplicative (Fin n → ℝ)` is
canonically isomorphic as a topological group to `PontryaginDual (Multiplicative (Fin n → ℝ))` via
the standard Euclidean inner-product pairing `(ξ, x) ↦ e^{2π i ∑_i ξ_i x_i}`. -/
def piRealMulEquiv (n : ℕ) :
    Multiplicative (Fin n → ℝ) ≃ₜ* PontryaginDual (Multiplicative (Fin n → ℝ)) :=
  let eCoord : (Fin n → Multiplicative ℝ) ≃ₜ* (Fin n → PontryaginDual (Multiplicative ℝ)) :=
    { toFun := fun f i ↦ realMulEquiv (f i), invFun := fun g i ↦ realMulEquiv.symm (g i)
      left_inv := fun f ↦ funext fun i ↦ realMulEquiv.symm_apply_apply (f i)
      right_inv := fun g ↦ funext fun i ↦ realMulEquiv.apply_symm_apply (g i)
      map_mul' := fun f₁ f₂ ↦ funext fun i ↦ _root_.map_mul realMulEquiv (f₁ i) (f₂ i)
      continuous_toFun := continuous_pi fun i ↦ realMulEquiv.continuous.comp (continuous_apply i)
      continuous_invFun :=
        continuous_pi fun i ↦ realMulEquiv.symm.continuous.comp (continuous_apply i) }
  ((multiplicativePiRealEquiv n).trans eCoord).trans
    ((piMulEquiv (fun _ : Fin n ↦ Multiplicative ℝ)).symm.trans
      (congr (multiplicativePiRealEquiv n)).symm)

/-- Pointwise inner-product formula for `PontryaginDual.piRealMulEquiv`. -/
@[simp, grind =]
theorem piRealMulEquiv_apply {n : ℕ} (ξ x : Multiplicative (Fin n → ℝ)) :
    piRealMulEquiv n ξ x =
      AddCircle.toCircle
        ((∑ i : Fin n, Multiplicative.toAdd ξ i * Multiplicative.toAdd x i : ℝ) :
          AddCircle (1 : ℝ)) := by
  have hprod : ∀ s : Finset (Fin n),
      (∏ i ∈ s, AddCircle.toCircle
        ((Multiplicative.toAdd ξ i * Multiplicative.toAdd x i : ℝ) : AddCircle (1 : ℝ))) =
      AddCircle.toCircle
        ((∑ i ∈ s, Multiplicative.toAdd ξ i * Multiplicative.toAdd x i : ℝ) :
          AddCircle (1 : ℝ)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, QuotientAddGroup.mk_add,
        AddCircle.toCircle_add, ih]
  simpa [piRealMulEquiv, multiplicativePiRealEquiv] using hprod Finset.univ

/-- Definitional characterization of `PontryaginDual.piRealMulEquiv`. -/
lemma piRealMulEquiv_def {n : ℕ} (ξ x : Multiplicative (Fin n → ℝ)) :
    piRealMulEquiv n ξ x =
      AddCircle.toCircle
        ((∑ i : Fin n, Multiplicative.toAdd ξ i * Multiplicative.toAdd x i : ℝ) :
          AddCircle (1 : ℝ)) :=
  piRealMulEquiv_apply ξ x

/-- Canonical bidual evaluation `bidualEvalHom (Multiplicative (Fin n → ℝ))` is a homeomorphism
for every `n : ℕ`. -/
theorem isHomeomorph_bidualEvalHom_multiplicative_pi_real (n : ℕ) :
    IsHomeomorph (bidualEvalHom (Multiplicative (Fin n → ℝ))) := by
  have hcomp : (bidualEvalHom (Multiplicative (Fin n → ℝ)) :
      Multiplicative (Fin n → ℝ) → PontryaginDual (PontryaginDual (Multiplicative (Fin n → ℝ)))) =
      (congr (piRealMulEquiv n).symm).symm ∘ piRealMulEquiv n :=
    funext fun x ↦ (congr (piRealMulEquiv n).symm).injective <| by
      rw [Function.comp_apply, ContinuousMulEquiv.apply_symm_apply]
      exact PontryaginDual.ext fun ξ ↦ by simp [mul_comm]
  rw [hcomp]
  exact (congr (piRealMulEquiv n).symm).symm.toHomeomorph.isHomeomorph.comp
    (piRealMulEquiv n).toHomeomorph.isHomeomorph

end PontryaginDual

/-! ### Section 2: Lattice and Compactness Properties of Pontryagin Annihilators -/

namespace Subgroup

@[simp]
theorem pontryaginAnnihilator_bot (G : Type*) [Group G] [TopologicalSpace G] :
    (⊥ : Subgroup G).pontryaginAnnihilator = ⊤ := by
  ext χ; simp [_root_.map_one]

@[simp]
theorem pontryaginAnnihilator_top (G : Type*) [Group G] [TopologicalSpace G] :
    (⊤ : Subgroup G).pontryaginAnnihilator = ⊥ := by
  ext χ
  simp only [mem_pontryaginAnnihilator, Subgroup.mem_top, forall_true_left, Subgroup.mem_bot]
  exact ⟨fun h ↦ PontryaginDual.ext h, fun h s ↦ by rw [h]; rfl⟩

/-- Inclusion of subgroups reverses inclusion of Pontryagin annihilators. -/
theorem pontryaginAnnihilator_antitone {G : Type*} [Group G] [TopologicalSpace G] :
    Antitone (pontryaginAnnihilator (G := G)) :=
  fun _ _ hle _ hχ ↦ mem_pontryaginAnnihilator.mpr fun s hs ↦
    mem_pontryaginAnnihilator.mp hχ s (hle hs)

/-- Every compact subset of the quotient of a weakly locally compact topological group by a
subgroup is covered by the image of a compact subset of the group. -/
theorem exists_isCompact_subset_image_quotientMk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] (S : Subgroup G)
    (K : Set (G ⧸ S)) (hK : IsCompact K) :
    ∃ L : Set G, IsCompact L ∧ K ⊆ QuotientGroup.mk '' L :=
  (QuotientGroup.isOpenMap_coe (N := S)).exists_isCompact_subset_image hK
    (fun q _ ↦ QuotientGroup.mk_surjective q)

/-! ### Section 3: Duality for LCA Groups Possessing a Compact Open Subgroup -/

/-- For any open subgroup `K` of a weakly locally compact topological group `H`, the Pontryagin
annihilator `K.toSubgroup.pontryaginAnnihilator` is compact. -/
theorem compactSpace_pontryaginAnnihilator_of_openSubgroup {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [WeaklyLocallyCompactSpace H]
    (K : OpenSubgroup H) [K.toSubgroup.Normal] :
    CompactSpace K.toSubgroup.pontryaginAnnihilator := by
  have _ : DiscreteTopology (H ⧸ K.toSubgroup) := QuotientGroup.discreteTopology K.isOpen
  exact (K.toSubgroup.pontryaginDualQuotientEquivAnnihilator
    (exists_isCompact_subset_image_quotientMk K.toSubgroup)).toHomeomorph.compactSpace

end Subgroup

namespace PontryaginDual

/-- Every continuous character on an open subgroup `K` of an abelian topological group `H` extends
to a continuous character on `H`. -/
theorem surjective_map_subtype_of_openSubgroup {H : Type*} [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] (K : OpenSubgroup H) :
    Surjective (map (⟨K.toSubgroup.subtype, continuous_subtypeVal⟩ : K →ₜ* H)) := by
  intro ψ
  let eCircle := TopologicalAddGroup.unitAddCircleEquivAdditiveCircle
  let ψAdd : Additive K →+ AddCircle (1 : ℝ) :=
    { toFun := fun k ↦ eCircle.symm (Additive.ofMul (ψ (Additive.toMul k)))
      map_zero' := by simp
      map_add' := fun k₁ k₂ ↦ by rw [toMul_add, _root_.map_mul, ofMul_mul, map_add] }
  let ιAdd : Additive K →+ Additive H :=
    { toFun := fun k ↦ Additive.ofMul (Additive.toMul k).val
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hι_inj : Injective ιAdd := fun _ _ hab ↦
    Additive.toMul.injective (Subtype.ext (Additive.ofMul.injective hab))
  obtain ⟨χAdd, hχAdd⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_comp_eq hι_inj ψAdd
  let χMon : H →* Circle :=
    { toFun := fun h ↦ Additive.toMul (eCircle (χAdd (Additive.ofMul h)))
      map_one' := by simp
      map_mul' := fun h₁ h₂ ↦ by rw [ofMul_mul, map_add, map_add, toMul_add] }
  have hχ_K : ∀ k : K, χMon k.val = ψ k := fun k ↦ by
    have hk := congrArg (fun u ↦ Additive.toMul (eCircle u))
      (DFunLike.congr_fun hχAdd (Additive.ofMul k))
    simpa [χMon, ψAdd, ιAdd] using hk
  have hχ_cont_one : ContinuousAt χMon 1 := by
    rw [ContinuousAt, _root_.map_one]
    intro W hW
    obtain ⟨V, hV_sub, hV_open, h1V⟩ :=
      mem_nhds_iff.mp (ψ.continuous.continuousAt (by rwa [_root_.map_one] : W ∈ 𝓝 (ψ 1)))
    refine mem_map.mpr (Filter.mem_of_superset
      ((K.isOpen.isOpenMap_subtypeVal V hV_open).mem_nhds ⟨1, h1V, rfl⟩) ?_)
    rintro _ ⟨k, hkV, rfl⟩
    change χMon k.val ∈ W; rw [hχ_K k]; exact hV_sub hkV
  exact ⟨⟨χMon, continuous_of_continuousAt_one χMon hχ_cont_one⟩, PontryaginDual.ext hχ_K⟩

private lemma injective_bidualEvalHom_of_compact_openSubgroup {H : Type*} [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    (K : OpenSubgroup H) [CompactSpace K] : Injective (bidualEvalHom H) := by
  rw [injective_iff_map_eq_one]
  intro h hh
  by_contra hne
  by_cases hhK : h ∈ K
  · obtain ⟨ψ, hψ⟩ := TopologicalGroup.exists_character_apply_ne_of_compactSpace
      (fun h1 ↦ hne (congrArg Subtype.val h1) : (⟨h, hhK⟩ : K) ≠ 1)
    obtain ⟨χ, hχ⟩ := surjective_map_subtype_of_openSubgroup K ψ
    exact hψ (((DFunLike.congr_fun hχ ⟨h, hhK⟩).symm.trans
      (DFunLike.congr_fun hh χ)).trans (_root_.map_one ψ).symm)
  · have _ : DiscreteTopology (H ⧸ K.toSubgroup) := QuotientGroup.discreteTopology K.isOpen
    have hq_ne : (QuotientGroup.mk h : H ⧸ K.toSubgroup) ≠ 1 := fun h1 ↦
      hhK ((QuotientGroup.eq_one_iff h).mp h1)
    have hb_ne : bidualEvalHom (H ⧸ K.toSubgroup) (QuotientGroup.mk h) ≠ 1 := fun h1 ↦
      hq_ne ((injective_bidualEvalHom_of_discreteTopology (H ⧸ K.toSubgroup))
        (h1.trans (_root_.map_one _).symm))
    have hall : ∀ ψ : PontryaginDual (H ⧸ K.toSubgroup), ψ (QuotientGroup.mk h) = 1 := fun ψ ↦
      DFunLike.congr_fun hh (ψ.comp ⟨QuotientGroup.mk' K.toSubgroup, QuotientGroup.continuous_mk⟩)
    exact hb_ne (PontryaginDual.ext hall)

private lemma mem_bidual_annihilator_iff_of_compact_openSubgroup {H : Type*} [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    (K : OpenSubgroup H) [CompactSpace K] (Φ : PontryaginDual (PontryaginDual H)) :
    Φ ∈ K.toSubgroup.pontryaginAnnihilator.pontryaginAnnihilator ↔
      ∃ k : K, bidualEvalHom H k.val = Φ := by
  let res : PontryaginDual H →ₜ* PontryaginDual K :=
    map ⟨K.toSubgroup.subtype, continuous_subtypeVal⟩
  refine ⟨fun hΦ ↦ ?_, ?_⟩
  · have hker : res.toMonoidHom.ker ≤ Φ.toMonoidHom.ker := fun χ hχ ↦
      Subgroup.mem_pontryaginAnnihilator.mp hΦ χ
        (Subgroup.mem_pontryaginAnnihilator.mpr fun h hh ↦ DFunLike.congr_fun hχ ⟨h, hh⟩)
    let eRes : (PontryaginDual H ⧸ res.toMonoidHom.ker) ≃* PontryaginDual K :=
      QuotientGroup.quotientKerEquivOfSurjective res.toMonoidHom
        (surjective_map_subtype_of_openSubgroup K)
    let Ψ : PontryaginDual (PontryaginDual K) :=
      ⟨(QuotientGroup.lift res.toMonoidHom.ker Φ.toMonoidHom hker).comp eRes.symm.toMonoidHom,
        continuous_of_discreteTopology⟩
    obtain ⟨k, hk⟩ := surjective_bidualEvalMonoidHom_of_compactSpace K Ψ
    refine ⟨k, PontryaginDual.ext fun χ ↦ ?_⟩
    have hkχ : (res χ) k = Ψ (res χ) := DFunLike.congr_fun hk (res χ)
    have hsymm : eRes.symm (res χ) = QuotientGroup.mk χ :=
      eRes.injective (eRes.apply_symm_apply (res χ))
    change χ k.val = Φ χ
    have hΨχ : Ψ (res χ) = Φ χ := by
      change (QuotientGroup.lift _ Φ.toMonoidHom hker) (eRes.symm (res χ)) = Φ χ
      rw [hsymm]; rfl
    exact hkχ.trans hΨχ
  · rintro ⟨k, rfl⟩
    exact Subgroup.mem_pontryaginAnnihilator.mpr fun χ hχ ↦
      Subgroup.mem_pontryaginAnnihilator.mp hχ k.val k.property

/-- **Pontryagin reflexivity for LCA groups with a compact open subgroup**: if `H` is a locally
compact Hausdorff abelian topological group possessing a compact open subgroup `K`, then canonical
bidual evaluation `bidualEvalHom H` is a homeomorphism. -/
theorem isHomeomorph_bidualEvalHom_of_compact_openSubgroup {H : Type*} [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
    (K : OpenSubgroup H) [CompactSpace K] : IsHomeomorph (bidualEvalHom H) := by
  have hinj := injective_bidualEvalHom_of_compact_openSubgroup K
  let Kperp := K.toSubgroup.pontryaginAnnihilator
  have _ : CompactSpace Kperp := Subgroup.compactSpace_pontryaginAnnihilator_of_openSubgroup K
  have hKperp_comp : IsCompact (Kperp : Set (PontryaginDual H)) :=
    Subtype.range_coe (s := (Kperp : Set (PontryaginDual H))) ▸
      isCompact_range continuous_subtypeVal
  let Kbidual : OpenSubgroup (PontryaginDual (PontryaginDual H)) :=
    { Kperp.pontryaginAnnihilator with
      isOpen' := Subgroup.isOpen_pontryaginAnnihilator hKperp_comp }
  have hsurj : Surjective (bidualEvalHom H) := fun Φ ↦ by
    have _ : DiscreteTopology (H ⧸ K.toSubgroup) := QuotientGroup.discreteTopology K.isOpen
    let eQ := K.toSubgroup.pontryaginDualQuotientEquivAnnihilator
      (Subgroup.exists_isCompact_subset_image_quotientMk K.toSubgroup)
    let ιKperp : Kperp →ₜ* PontryaginDual H := ⟨Kperp.subtype, continuous_subtypeVal⟩
    let Θ : PontryaginDual (PontryaginDual (H ⧸ K.toSubgroup)) :=
      Φ.comp (ιKperp.comp eQ.toContinuousMonoidHom)
    obtain ⟨q, hq⟩ := surjective_bidualEvalHom_of_discreteTopology (H ⧸ K.toSubgroup) Θ
    obtain ⟨h₀, rfl⟩ := QuotientGroup.mk_surjective q
    have hmem : Φ * (bidualEvalHom H h₀)⁻¹ ∈ Kperp.pontryaginAnnihilator :=
      Subgroup.mem_pontryaginAnnihilator.mpr fun χ hχ ↦ by
        let ψ := eQ.symm ⟨χ, hχ⟩
        have hχ_eq : (eQ ψ).val = χ := congrArg Subtype.val (eQ.apply_symm_apply ⟨χ, hχ⟩)
        have hΘψ : ψ (QuotientGroup.mk h₀) = Φ (eQ ψ).val := DFunLike.congr_fun hq ψ
        have hψ_mk : ψ (QuotientGroup.mk h₀) = χ h₀ :=
          K.toSubgroup.pontryaginDualQuotientEquivAnnihilator_symm_apply_mk _ ⟨χ, hχ⟩ h₀
        change Φ χ * (χ h₀)⁻¹ = 1
        rw [← hχ_eq, ← hΘψ, hψ_mk, hχ_eq, mul_inv_cancel]
    obtain ⟨k, hk⟩ := (mem_bidual_annihilator_iff_of_compact_openSubgroup K _).mp hmem
    refine ⟨k.val * h₀, ?_⟩
    rw [_root_.map_mul, hk, inv_mul_cancel_right]
  let e := MulEquiv.ofBijective (bidualEvalHom H) ⟨hinj, hsurj⟩
  let evK : K → Kbidual := fun k ↦
    ⟨bidualEvalHom H k.val,
      Subgroup.mem_pontryaginAnnihilator.mpr fun χ hχ ↦
        Subgroup.mem_pontryaginAnnihilator.mp hχ k.val k.property⟩
  have hevK_cont : Continuous evK :=
    ((bidualEvalHom H).continuous.comp continuous_subtypeVal).subtype_mk _
  have hevK_bij : Bijective evK :=
    ⟨fun k₁ k₂ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)),
      fun ⟨Ψ, hΨ⟩ ↦ let ⟨k, hk⟩ :=
        (mem_bidual_annihilator_iff_of_compact_openSubgroup K Ψ).mp hΨ; ⟨k, Subtype.ext hk⟩⟩
  let hHomeoK : K ≃ₜ Kbidual :=
    hevK_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective evK hevK_bij)
  have hsymm_cont : Continuous e.symm := by
    refine continuous_of_continuousAt_one e.symm ?_
    rw [ContinuousAt, _root_.map_one]
    intro U hU
    have hUK : (Subtype.val : K → H) ⁻¹' U ∈ 𝓝 (1 : K) :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds hU
    have h1_eq : hHomeoK 1 = (1 : Kbidual) := Subtype.ext (_root_.map_one (bidualEvalHom H))
    have hVKb : hHomeoK '' ((Subtype.val : K → H) ⁻¹' U) ∈ 𝓝 (1 : Kbidual) := by
      rw [← h1_eq]; exact hHomeoK.isOpenMap.image_mem_nhds hUK
    obtain ⟨W₀, hW₀_sub, hW₀_open, h1W₀⟩ := mem_nhds_iff.mp hVKb
    refine mem_map.mpr (Filter.mem_of_superset
      ((Kbidual.isOpen.isOpenMap_subtypeVal W₀ hW₀_open).mem_nhds ⟨1, h1W₀, rfl⟩) ?_)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨k, hkU, hkw⟩ := hW₀_sub hw
    have hek : e k.val = w.val := congrArg Subtype.val hkw
    change e.symm w.val ∈ U
    rw [← hek, e.symm_apply_apply]; exact hkU
  let eTop : H ≃ₜ* PontryaginDual (PontryaginDual H) :=
    { e with
      continuous_toFun := (bidualEvalHom H).continuous
      continuous_invFun := hsymm_cont }
  exact eTop.toHomeomorph.isHomeomorph

/-! ### Section 4: Full Pontryagin–van Kampen Duality, Annihilators, and Character Extension -/

/-- **Pontryagin–van Kampen Duality Theorem**: for every locally compact Hausdorff abelian
topological group `G`, the canonical bidual evaluation homomorphism
`bidualEvalHom G : G →ₜ* PontryaginDual (PontryaginDual G)` is a homeomorphism. -/
theorem isHomeomorph_bidualEvalHom (G : Type u) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    IsHomeomorph (bidualEvalHom G) := by
  obtain ⟨n, H, K, hH_closed, _, ⟨e⟩⟩ := TopologicalGroup.exists_vectorSplitting G
  have _ : LocallyCompactSpace H := hH_closed.locallyCompactSpace
  exact isHomeomorph_bidualEvalHom_of_continuousMulEquiv e
    (isHomeomorph_bidualEvalHom_prod (isHomeomorph_bidualEvalHom_multiplicative_pi_real n)
      (isHomeomorph_bidualEvalHom_of_compact_openSubgroup K))

/-- **Bundled Pontryagin–van Kampen Duality**: canonical bidual evaluation as a topological group
isomorphism `G ≃ₜ* PontryaginDual (PontryaginDual G)` for any locally compact Hausdorff abelian
group `G`. -/
def evalEquiv (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] : G ≃ₜ* PontryaginDual (PontryaginDual G) :=
  let h := isHomeomorph_bidualEvalHom G
  { MulEquiv.ofBijective (bidualEvalHom G) h.bijective with
    continuous_toFun := h.continuous
    continuous_invFun := h.homeomorph.symm.continuous }

/-- Definitional characterization of `PontryaginDual.evalEquiv`. -/
lemma evalEquiv_def (G : Type u) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (g : G) : evalEquiv G g = bidualEvalHom G g := rfl

@[simp, grind =]
theorem evalEquiv_apply {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (g : G) (χ : PontryaginDual G) :
    evalEquiv G g χ = χ g := rfl

@[simp, grind =]
theorem apply_evalEquiv_symm {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (Φ : PontryaginDual (PontryaginDual G))
    (χ : PontryaginDual G) : χ ((evalEquiv G).symm Φ) = Φ χ :=
  DFunLike.congr_fun ((evalEquiv G).apply_symm_apply Φ) χ

@[simp]
theorem evalEquiv_symm_bidualEvalHom {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (g : G) :
    (evalEquiv G).symm (bidualEvalHom G g) = g :=
  (evalEquiv G).symm_apply_apply g

/-- **Character separation for locally compact Hausdorff abelian groups**: for every nontrivial
element `g ≠ 1` of a locally compact Hausdorff abelian group `G`, there exists a continuous
character `χ : PontryaginDual G` with `χ g ≠ 1`. -/
theorem exists_apply_ne_one_of_ne_one {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {g : G} (hg : g ≠ 1) :
    ∃ χ : PontryaginDual G, χ g ≠ 1 := by
  by_contra hall
  push Not at hall
  exact hg ((evalEquiv G).injective ((PontryaginDual.ext hall).trans (_root_.map_one _).symm))

/-- Continuous characters separate distinct points of any locally compact Hausdorff abelian
group `G`. -/
theorem exists_apply_ne_of_ne {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {g₁ g₂ : G} (hne : g₁ ≠ g₂) :
    ∃ χ : PontryaginDual G, χ g₁ ≠ χ g₂ := by
  obtain ⟨χ, hχ⟩ := exists_apply_ne_one_of_ne_one (mt mul_inv_eq_one.mp hne)
  exact ⟨χ, fun heq ↦ hχ (by rw [_root_.map_mul, map_inv, heq, mul_inv_cancel])⟩

/-- **Double Annihilator Theorem** (elementwise form): for a closed subgroup `S` of a locally
compact abelian group `G` and `g : G`, every `χ ∈ S.pontryaginAnnihilator` vanishes at `g` if and
only if `g ∈ S`. -/
theorem forall_apply_eq_one_iff_mem_of_isClosed {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {S : Subgroup G}
    (hS : IsClosed (S : Set G)) (g : G) :
    (∀ χ ∈ S.pontryaginAnnihilator, χ g = 1) ↔ g ∈ S := by
  refine ⟨fun hall ↦ ?_, fun hg χ hχ ↦ Subgroup.mem_pontryaginAnnihilator.mp hχ g hg⟩
  by_contra hnot
  have _ : T1Space (G ⧸ S) := QuotientGroup.t1Space_iff.mpr hS
  have hmk_ne : (QuotientGroup.mk g : G ⧸ S) ≠ 1 := fun h1 ↦
    hnot ((QuotientGroup.eq_one_iff g).mp h1)
  obtain ⟨ψ, hψ⟩ := exists_apply_ne_one_of_ne_one hmk_ne
  let eQ := S.pontryaginDualQuotientEquivAnnihilator
    (Subgroup.exists_isCompact_subset_image_quotientMk S)
  have hval := hall (eQ ψ).val (eQ ψ).property
  rw [Subgroup.coe_pontryaginDualQuotientEquivAnnihilator_apply, map_apply,
    Subgroup.quotientMkContinuousMonoidHom_apply] at hval
  exact hψ hval

/-- **Double Annihilator Theorem** (unpacked character form): for a closed subgroup `S ≤ G` of a
locally compact abelian group `G`,
`(∀ χ : PontryaginDual G, (∀ s ∈ S, χ s = 1) → χ g = 1)` holds if and only if `g ∈ S`. -/
theorem forall_apply_eq_one_of_forall_mem_iff_mem_of_isClosed {G : Type u} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    {S : Subgroup G} (hS : IsClosed (S : Set G)) (g : G) :
    (∀ χ : PontryaginDual G, (∀ s ∈ S, χ s = 1) → χ g = 1) ↔ g ∈ S := by
  simpa only [← Subgroup.mem_pontryaginAnnihilator] using
    forall_apply_eq_one_iff_mem_of_isClosed hS g

end PontryaginDual

namespace Subgroup

/-- **Double Annihilator Theorem** (bundled subgroup form): pulling back the double annihilator
`S.pontryaginAnnihilator.pontryaginAnnihilator` along `bidualEvalHom G` recovers any closed
subgroup `S` of a locally compact abelian group `G`. -/
theorem comap_bidualEvalHom_pontryaginAnnihilator_pontryaginAnnihilator {G : Type u} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    {S : Subgroup G} (hS : IsClosed (S : Set G)) :
    S.pontryaginAnnihilator.pontryaginAnnihilator.comap
      (PontryaginDual.bidualEvalHom G).toMonoidHom = S := by
  ext g
  simp only [Subgroup.mem_comap, Subgroup.mem_pontryaginAnnihilator]
  exact PontryaginDual.forall_apply_eq_one_of_forall_mem_iff_mem_of_isClosed hS g

end Subgroup

namespace PontryaginDual

/-- Topological group isomorphism `S ≃ₜ* S.pontryaginAnnihilator.pontryaginAnnihilator` induced by
restricting `evalEquiv G` to a closed subgroup `S ≤ G`. -/
def doubleAnnihilatorEquiv {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] (S : Subgroup G) (hS : IsClosed (S : Set G)) :
    S ≃ₜ* S.pontryaginAnnihilator.pontryaginAnnihilator where
  toFun s :=
    ⟨evalEquiv G s.val,
      Subgroup.mem_pontryaginAnnihilator.mpr fun χ hχ ↦
        Subgroup.mem_pontryaginAnnihilator.mp hχ s.val s.property⟩
  invFun Φ :=
    ⟨(evalEquiv G).symm Φ.val,
      (forall_apply_eq_one_iff_mem_of_isClosed hS _).mp fun χ hχ ↦ by
        rw [apply_evalEquiv_symm]
        exact Subgroup.mem_pontryaginAnnihilator.mp Φ.property χ hχ⟩
  left_inv s := Subtype.ext ((evalEquiv G).symm_apply_apply s.val)
  right_inv Φ := Subtype.ext ((evalEquiv G).apply_symm_apply Φ.val)
  map_mul' s₁ s₂ := Subtype.ext (_root_.map_mul (evalEquiv G) s₁.val s₂.val)
  continuous_toFun := ((evalEquiv G).continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((evalEquiv G).symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Definitional characterization of `PontryaginDual.doubleAnnihilatorEquiv`. -/
lemma doubleAnnihilatorEquiv_def {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (S : Subgroup G)
    (hS : IsClosed (S : Set G)) (s : S) :
    (doubleAnnihilatorEquiv S hS s).val = evalEquiv G s.val := rfl

@[simp, grind =]
theorem doubleAnnihilatorEquiv_apply {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {S : Subgroup G}
    (hS : IsClosed (S : Set G)) (s : S) (χ : PontryaginDual G) :
    (doubleAnnihilatorEquiv S hS s).val χ = χ s.val := rfl

@[simp]
theorem coe_doubleAnnihilatorEquiv_symm {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {S : Subgroup G}
    (hS : IsClosed (S : Set G)) (Φ : S.pontryaginAnnihilator.pontryaginAnnihilator) :
    ((doubleAnnihilatorEquiv S hS).symm Φ : G) = (evalEquiv G).symm Φ.val := rfl

/-- **Subgroup-quotient Pontryagin duality**: for any closed subgroup `S` of a locally compact
Hausdorff abelian group `G`, `PontryaginDual S` is canonically isomorphic as a topological group to
`PontryaginDual G ⧸ S.pontryaginAnnihilator`, with inverse sending each coset `QuotientGroup.mk χ`
to the restricted character `χ|_S`. -/
def subgroupDualEquivQuotientAnnihilator {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (S : Subgroup G)
    (hS : IsClosed (S : Set G)) :
    PontryaginDual S ≃ₜ* (PontryaginDual G ⧸ S.pontryaginAnnihilator) := by
  have hA : IsClosed (S.pontryaginAnnihilator : Set (PontryaginDual G)) :=
    Subgroup.isClosed_pontryaginAnnihilator S
  have _ : T1Space (PontryaginDual G ⧸ S.pontryaginAnnihilator) :=
    QuotientGroup.t1Space_iff.mpr hA
  let eSDual : S ≃ₜ* PontryaginDual (PontryaginDual G ⧸ S.pontryaginAnnihilator) :=
    (doubleAnnihilatorEquiv S hS).trans
      (S.pontryaginAnnihilator.pontryaginDualQuotientEquivAnnihilator
        (Subgroup.exists_isCompact_subset_image_quotientMk S.pontryaginAnnihilator)).symm
  exact (congr eSDual).trans (evalEquiv (PontryaginDual G ⧸ S.pontryaginAnnihilator)).symm

@[simp, grind =]
theorem subgroupDualEquivQuotientAnnihilator_symm_apply_mk {G : Type u} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {S : Subgroup G} (hS : IsClosed (S : Set G)) (χ : PontryaginDual G) (s : S) :
    (subgroupDualEquivQuotientAnnihilator S hS).symm (QuotientGroup.mk χ) s = χ s.val := by
  simp [subgroupDualEquivQuotientAnnihilator, ContinuousMulEquiv.symm_symm]

/-- Definitional characterization of `(subgroupDualEquivQuotientAnnihilator S hS).symm`. -/
lemma subgroupDualEquivQuotientAnnihilator_def {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {S : Subgroup G}
    (hS : IsClosed (S : Set G)) (χ : PontryaginDual G) :
    (subgroupDualEquivQuotientAnnihilator S hS).symm (QuotientGroup.mk χ) =
      map ⟨S.subtype, continuous_subtypeVal⟩ χ :=
  PontryaginDual.ext fun s ↦ subgroupDualEquivQuotientAnnihilator_symm_apply_mk hS χ s

/-- Restriction `PontryaginDual G →ₜ* PontryaginDual S` to any closed subgroup `S` of a locally
compact Hausdorff abelian group `G` is surjective. -/
theorem surjective_map_subtype_of_isClosed {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {S : Subgroup G}
    (hS : IsClosed (S : Set G)) :
    Surjective (map (⟨S.subtype, continuous_subtypeVal⟩ : S →ₜ* G)) := by
  intro ψ
  obtain ⟨χ, hχ⟩ := QuotientGroup.mk_surjective (subgroupDualEquivQuotientAnnihilator S hS ψ)
  refine ⟨χ, ?_⟩
  calc map ⟨S.subtype, continuous_subtypeVal⟩ χ
      = (subgroupDualEquivQuotientAnnihilator S hS).symm (QuotientGroup.mk χ) :=
        (subgroupDualEquivQuotientAnnihilator_def hS χ).symm
    _ = (subgroupDualEquivQuotientAnnihilator S hS).symm
          (subgroupDualEquivQuotientAnnihilator S hS ψ) := by rw [hχ]
    _ = ψ := (subgroupDualEquivQuotientAnnihilator S hS).symm_apply_apply ψ

/-- **Closed subgroup character extension**: every continuous character `ψ : PontryaginDual S` on a
closed subgroup `S` of a locally compact Hausdorff abelian group `G` extends to a continuous
character `χ : PontryaginDual G`. -/
theorem exists_extension_of_isClosed {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {S : Subgroup G}
    (hS : IsClosed (S : Set G)) (ψ : PontryaginDual S) :
    ∃ χ : PontryaginDual G, χ.comp ⟨S.subtype, continuous_subtypeVal⟩ = ψ :=
  surjective_map_subtype_of_isClosed hS ψ

/-- Restriction `PontryaginDual G →ₜ* PontryaginDual S` to a closed subgroup `S ≤ G` is an open
map. -/
theorem isOpenMap_map_subtype_of_isClosed {G : Type u} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {S : Subgroup G}
    (hS : IsClosed (S : Set G)) :
    IsOpenMap (map (⟨S.subtype, continuous_subtypeVal⟩ : S →ₜ* G)) := by
  have hcomp : (map (⟨S.subtype, continuous_subtypeVal⟩ : S →ₜ* G) :
      PontryaginDual G → PontryaginDual S) =
      (subgroupDualEquivQuotientAnnihilator S hS).symm ∘ QuotientGroup.mk :=
    funext fun χ ↦ (subgroupDualEquivQuotientAnnihilator_def hS χ).symm
  rw [hcomp]
  exact (subgroupDualEquivQuotientAnnihilator S hS).symm.toHomeomorph.isOpenMap.comp
    (QuotientGroup.isOpenMap_coe (N := S.pontryaginAnnihilator))

/-! ### Section 5: Concrete Witnesses and Sharpness of Hypotheses -/

/-- Positive witness on a mixed-type locally compact Hausdorff abelian group
`Multiplicative ℝ × Circle × Multiplicative ℤ` that is simultaneously non-compact, non-discrete,
and disconnected. -/
theorem isHomeomorph_bidualEvalHom_real_prod_circle_prod_int :
    IsHomeomorph (bidualEvalHom (Multiplicative ℝ × Circle × Multiplicative ℤ)) :=
  isHomeomorph_bidualEvalHom (Multiplicative ℝ × Circle × Multiplicative ℤ)

/-- **Sharpness of `T2Space` in Pontryagin–van Kampen duality**: on any nontrivial abelian group `G`
equipped with the indiscrete topology `tG = ⊤` (which is automatically a compact, locally compact,
connected topological group), `bidualEvalHom G` collapses `G` to `1` and fails to be a
homeomorphism. -/
theorem not_isHomeomorph_bidualEvalHom_of_eq_top {G : Type*} [CommGroup G] [Nontrivial G]
    [tG : TopologicalSpace G] (ht : tG = ⊤) [WeaklyLocallyCompactSpace G] :
    ¬ IsHomeomorph (bidualEvalHom G) := by
  intro hhomeo
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have htriv : ∀ χ : PontryaginDual G, χ = 1 := fun χ ↦ PontryaginDual.ext fun x ↦ by
    have hnhds : 𝓝 x = 𝓝 (1 : G) := by subst ht; simp [nhds_top]
    have h1 : Tendsto χ (𝓝 (1 : G)) (𝓝 (χ x)) := hnhds ▸ χ.continuous.tendsto x
    exact (tendsto_nhds_unique h1 (χ.continuous.tendsto 1)).trans (_root_.map_one χ)
  have heq : bidualEvalHom G g = bidualEvalHom G 1 :=
    PontryaginDual.ext fun χ ↦ by rw [htriv χ]; rfl
  exact hg (hhomeo.injective heq)

/-- **Sharpness of `LocallyCompactSpace`**: on the connected Fréchet group
`Multiplicative (ℕ → ℝ)` (which fails local compactness), the Pontryagin dual
`PontryaginDual (Multiplicative (ℕ → ℝ))` is not locally compact, so `PontryaginDual` leaves the
category of locally compact abelian groups without local compactness of the primal group. -/
theorem not_locallyCompactSpace_pontryaginDual_multiplicative_nat_arrow_real :
    ¬ LocallyCompactSpace (PontryaginDual (Multiplicative (ℕ → ℝ))) := by
  intro hlc
  obtain ⟨C, hC_comp, hC_nhds⟩ :=
    exists_compact_mem_nhds (1 : PontryaginDual (Multiplicative (ℕ → ℝ)))
  let toC : PontryaginDual (Multiplicative (ℕ → ℝ)) → C(Multiplicative (ℕ → ℝ), Circle) :=
    fun χ ↦ (χ : Multiplicative (ℕ → ℝ) →ₜ* Circle).toContinuousMap
  have hind : IsInducing toC := ⟨rfl⟩
  rw [hind.nhds_eq_comap, Filter.mem_comap] at hC_nhds
  obtain ⟨W, hW_nhds, hW_sub⟩ := hC_nhds
  have hbasis := Circle.hasBasis_centeredArc_div_two_pow.nhds_continuousMapConst
    (X := Multiplicative (ℕ → ℝ))
  have h1eq : (ContinuousMap.const (Multiplicative (ℕ → ℝ)) (1 : Circle)) =
      toC (1 : PontryaginDual (Multiplicative (ℕ → ℝ))) := rfl
  rw [← h1eq] at hW_nhds
  obtain ⟨⟨K, m⟩, ⟨hK_comp, _⟩, hKW⟩ := hbasis.mem_iff.mp hW_nhds
  let r : ℝ := Real.pi / 2 ^ (m + 1)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hbound : ∀ k : ℕ, ∃ M : ℝ, 0 < M ∧
      ∀ x ∈ K, |(Multiplicative.toAdd x) k| ≤ M := fun k ↦ by
    obtain ⟨R, hR⟩ := (hK_comp.image
      ((continuous_apply k).comp continuous_toAdd)).isBounded.subset_closedBall 0
    refine ⟨max R 1, by positivity, fun x hx ↦ ?_⟩
    have hmem : (Multiplicative.toAdd x) k ∈ Metric.closedBall (0 : ℝ) R := hR ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact hmem.trans (le_max_left R 1)
  choose M hM_pos hM_le using hbound
  let ε : ℕ → ℝ := fun k ↦ r / (4 * Real.pi * M k)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦
    div_pos hr_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (hM_pos k))
  let seq : ℕ → PontryaginDual (Multiplicative (ℕ → ℝ)) := fun k ↦
    { toFun := fun x ↦
        AddCircle.toCircle ((ε k * (Multiplicative.toAdd x) k : ℝ) : AddCircle (1 : ℝ))
      map_one' := by simp
      map_mul' := fun x y ↦ by
        rw [toAdd_mul, Pi.add_apply, mul_add, QuotientAddGroup.mk_add, AddCircle.toCircle_add]
      continuous_toFun := AddCircle.continuous_toCircle.comp (continuous_quotient_mk'.comp
        (continuous_const.mul ((continuous_apply k).comp continuous_toAdd))) }
  have hseq_C : ∀ k : ℕ, seq k ∈ C := fun k ↦ hW_sub (hKW fun x hx ↦ by
    change AddCircle.toCircle ((ε k * (Multiplicative.toAdd x) k : ℝ) : AddCircle (1 : ℝ)) ∈
      Circle.centeredArc r
    rw [AddCircle.toCircle_apply_mk, div_one]
    refine ⟨2 * Real.pi * (ε k * (Multiplicative.toAdd x) k), ?_, rfl⟩
    change |2 * Real.pi * (ε k * (Multiplicative.toAdd x) k)| < r
    rw [abs_mul (2 * Real.pi), abs_of_pos Real.two_pi_pos, abs_mul, abs_of_pos (hε_pos k)]
    have h1 : 2 * Real.pi * (ε k * |(Multiplicative.toAdd x) k|) ≤
        2 * Real.pi * (ε k * M k) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hM_le k x hx) (hε_pos k).le) Real.two_pi_pos.le
    have h2 : 2 * Real.pi * (ε k * M k) = r / 2 := by
      dsimp [ε]; field_simp [Real.pi_pos.ne', (hM_pos k).ne']; ring
    linarith)
  obtain ⟨χ₀, _, hcl⟩ := hC_comp.exists_clusterPt (Filter.tendsto_principal.mpr
    (Filter.Eventually.of_forall hseq_C) : Tendsto seq atTop (𝓟 C))
  have heval_eq : ∀ (w : Multiplicative (ℕ → ℝ)) (z : Circle),
      (∀ᶠ k in atTop, seq k w = z) → χ₀ w = z := fun w z hev ↦ by
    by_contra hne
    have hU : {χ : PontryaginDual (Multiplicative (ℕ → ℝ)) | χ w ≠ z} ∈ 𝓝 χ₀ :=
      (isClosed_singleton.isOpen_compl.preimage
        (continuous_eval_const (F := Multiplicative (ℕ → ℝ) →ₜ* Circle) w)).mem_nhds hne
    have hfreq : ∃ᶠ k in atTop, seq k w ≠ z := Filter.frequently_map.mp (hcl.frequently hU)
    obtain ⟨k, hk_ne, hk_eq⟩ := (hfreq.and_eventually hev).exists
    exact hk_ne hk_eq
  let y : Multiplicative (ℕ → ℝ) := Multiplicative.ofAdd (fun k ↦ 1 / (2 * ε k))
  have hy_val : χ₀ y = -1 := heval_eq y (-1) (Filter.Eventually.of_forall fun k ↦ by
    change AddCircle.toCircle ((ε k * (1 / (2 * ε k)) : ℝ) : AddCircle (1 : ℝ)) = -1
    have hmul : ε k * (1 / (2 * ε k)) = (1 : ℝ) / 2 := by field_simp [(hε_pos k).ne']
    rw [hmul, AddCircle.toCircle_half_period (one_ne_zero : (1 : ℝ) ≠ 0)])
  let ym : ℕ → Multiplicative (ℕ → ℝ) := fun N ↦
    Multiplicative.ofAdd (fun k ↦ if k < N then 1 / (2 * ε k) else 0)
  have hym_val : ∀ N : ℕ, χ₀ (ym N) = 1 := fun N ↦
    heval_eq (ym N) 1 (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ by
      change AddCircle.toCircle ((ε k * (if k < N then 1 / (2 * ε k) else 0) : ℝ) :
        AddCircle (1 : ℝ)) = 1
      simp [not_lt.mpr hk]⟩)
  have hym_tendsto : Tendsto ym atTop (𝓝 y) :=
    continuous_ofAdd.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun k ↦
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨k + 1, fun N hN ↦ by
        simp [Nat.lt_of_succ_le hN]⟩))
  have h1_eq : χ₀ y = 1 := tendsto_nhds_unique ((χ₀.continuous.tendsto y).comp hym_tendsto)
    ((tendsto_const_nhds (x := (1 : Circle))).congr fun N ↦ (hym_val N).symm)
  have hre := congrArg (fun z : Circle ↦ (z : ℂ).re) (hy_val.symm.trans h1_eq)
  norm_num at hre

/-- **Sharpness of `IsClosed` in the Double Annihilator Theorem**: the dense rational subgroup of
`Multiplicative ℝ` has trivial Pontryagin annihilator, so every element in its double annihilator
(in particular `Multiplicative.ofAdd √2`) fails to recover the non-closed subgroup. -/
theorem exists_notMem_and_forall_pontryaginAnnihilator_eq_one_rat_range :
    ∃ (S : Subgroup (Multiplicative ℝ)) (g : Multiplicative ℝ),
      g ∉ S ∧ ∀ χ ∈ S.pontryaginAnnihilator, χ g = 1 := by
  let S : Subgroup (Multiplicative ℝ) :=
    { carrier := Multiplicative.ofAdd '' Set.range ((↑) : ℚ → ℝ)
      one_mem' := ⟨0, ⟨0, Rat.cast_zero⟩, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨_, ⟨q₁, rfl⟩, rfl⟩ ⟨_, ⟨q₂, rfl⟩, rfl⟩
        exact ⟨((q₁ + q₂ : ℚ) : ℝ), ⟨q₁ + q₂, rfl⟩, by rw [Rat.cast_add, ofAdd_add]⟩
      inv_mem' := by
        rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
        exact ⟨((-q : ℚ) : ℝ), ⟨-q, rfl⟩, by rw [Rat.cast_neg, ofAdd_neg]⟩ }
  refine ⟨S, Multiplicative.ofAdd (Real.sqrt 2), ?_, fun χ hχ ↦ ?_⟩
  · rintro ⟨_, ⟨q, hq⟩, heq⟩
    exact irrational_sqrt_two ⟨q, hq.trans (Multiplicative.ofAdd.injective heq)⟩
  · have hclosed : IsClosed {x : Multiplicative ℝ | χ x = 1} :=
      isClosed_singleton.preimage χ.continuous
    have hdense : Dense (S : Set (Multiplicative ℝ)) :=
      Multiplicative.ofAdd.surjective.denseRange.dense_image continuous_ofAdd Rat.denseRange_cast
    exact (hclosed.closure_subset_iff.mpr fun s hs ↦
      Subgroup.mem_pontryaginAnnihilator.mp hχ s hs) (hdense _)

end PontryaginDual

end
