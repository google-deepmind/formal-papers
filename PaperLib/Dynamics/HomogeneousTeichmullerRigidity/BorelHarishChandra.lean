module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticProjective
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SiegelReduction

import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Group.ProperlyDiscontinuous
import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Borel–Harish-Chandra Lattice Theorem for $\mathrm{SL}_n(\mathbb{Z})$ and $\mathrm{PGL}_n$

Pure-proof under standard Lean axioms of the Borel–Harish-Chandra theorem for the split arithmetic
subgroups
$\mathrm{SL}_n(\mathbb{Z}) \le \mathrm{SL}_n(\mathbb{R})$ and
$\mathrm{PGL}_n(\mathbb{Z}) \le \mathrm{PGL}_n(\mathbb{R})$ ($n \ge 1$):

1. **Finite-measure covering criterion**: a discrete countable subgroup $\Gamma \le G$ of a
   second-countable locally compact Hausdorff topological group $G$ with left Haar measure $\mu$
   is a finite-covolume measure lattice (`Subgroup.IsMeasureLattice`) whenever there exists a
   measurable set $S \subseteq G$ of finite $\mu$-measure whose $\Gamma$-translates cover $G$.
2. **Haar covolume of $\mathrm{SL}_n(\mathbb{Z}) \le \mathrm{SL}_n(\mathbb{R})$**: pulling back
   the $\mathrm{GL}_n^+(\mathbb{R})$-invariant measure $(\det A)^{-n}\,dA$ along the open
   embedding $\mathbb{R}_{>0} \times \mathrm{SL}_n(\mathbb{R}) \hookrightarrow M_n(\mathbb{R})$
   and comparing with the product Haar measure via uniqueness of Haar measure transfers the finite
   Lebesgue cone-volume bound (`Dynamics.volume_annulus_siegelLeftSet_lt_top`) to finite Haar
   measure of `Dynamics.siegelLeftSet n`.
3. **Descent to $\mathrm{PGL}_n(\mathbb{Z}) \le \mathrm{PGL}_n(\mathbb{R})$**:
   - For odd $n$, $\mathrm{SL}_n(\mathbb{R}) \to \mathrm{PGL}_n(\mathbb{R})$ is a topological group
     isomorphism identifying $\mathrm{SL}_n(\mathbb{Z})$ with $\mathrm{PGL}_n(\mathbb{Z})$.
   - For even $n \ge 2$, $\mathrm{SL}_n(\mathbb{R}) \to \mathrm{PGL}_n(\mathbb{R})$ is an open
     proper $2$-to-$1$ map onto the index-$2$ positive-determinant subgroup
     $\mathrm{PGL}_n^+(\mathbb{R})$, and summing its pushforward with its left translate by
     $\mathrm{diag}(-1, 1, \dots, 1)$ yields a regular Haar measure on $\mathrm{PGL}_n(\mathbb{R})$
     for which $\mathrm{PGL}_n(\mathbb{Z})$ is a finite-covolume measure lattice.

## Main declarations

- `Dynamics.borelHarishChandra_specialLinearIntLattice`: $\mathrm{SL}_n(\mathbb{Z})$ is a
  finite-covolume measure lattice in $\mathrm{SL}_n(\mathbb{R})$ ($n \ge 1$).
- `Dynamics.borelHarishChandra_pglIntLattice_proof`: combined proof for both
  $\mathrm{PGL}_n(\mathbb{Z}) \le \mathrm{PGL}_n(\mathbb{R})$ and
  $\mathrm{SL}_n(\mathbb{Z}) \le \mathrm{SL}_n(\mathbb{R})$ ($n \ge 1$).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Matrix MatrixGroups NNReal Pointwise

namespace Dynamics

section PrivateBorelHarishChandra

/-! ### 1. Finite-measure covering criterion for measure lattices -/

private lemma isMeasureLattice_of_exists_finite_cover
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {Γ : Subgroup G} [DiscreteTopology Γ] [Countable Γ]
    {μ : Measure G} [μ.IsHaarMeasure]
    {S : Set G} (hS_meas : MeasurableSet S) (hS_ne : μ S ≠ ⊤)
    (hcov : ∀ g : G, ∃ γ ∈ Γ, γ * g ∈ S) :
    Γ.IsMeasureLattice μ := by
  have hfree : (TauCeti.freeLocus Γ G : Set G)ᶜ = ∅ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not,
      SetLike.mem_coe, TauCeti.mem_freeLocus, Subgroup.eq_bot_iff_forall]
    intro γ hγ
    exact Subtype.ext (mul_eq_right.mp (MulAction.mem_stabilizer_iff.mp hγ))
  obtain ⟨F, hF_meas, hF_disj, hF⟩ :=
    μ.exists_isFundamentalDomain_of_properlyDiscontinuousSMul (G := Γ)
      (by rw [hfree, measure_empty])
  have hfd : HasFundamentalDomain Γ G μ := ⟨F, hF⟩
  have hsmul_inv : SMulInvariantMeasure Γ G μ :=
    ⟨fun γ _ _ ↦ measure_preimage_mul μ (γ : G) _⟩
  have hcov_pos : 0 < covolume Γ G μ :=
    MeasureTheory.covolume_pos (G := Γ) (α := G) (μ := μ) (NeZero.ne μ)
  have hF_le : μ F ≤ μ S := by
    have hF_sub : F ⊆ ⋃ γ : Γ, F ∩ (γ : G)⁻¹ • S := by
      intro x hx
      obtain ⟨γ, hγ, hγx⟩ := hcov x
      refine Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, hx, ?_⟩
      exact ⟨γ * x, hγx, by simp⟩
    have hsmul_inter : ∀ γ : Γ,
        (γ : G) • (F ∩ (γ : G)⁻¹ • S) = (γ • F) ∩ S := fun γ ↦ by
      ext y
      simp only [Set.mem_smul_set, Set.mem_inter_iff, Subgroup.smul_def]
      constructor
      · rintro ⟨x, ⟨hxF, ⟨s, hsS, hxs⟩⟩, rfl⟩
        refine ⟨⟨x, hxF, rfl⟩, ?_⟩
        rw [← hxs, smul_eq_mul, smul_eq_mul, mul_inv_cancel_left]
        exact hsS
      · rintro ⟨⟨x, hxF, rfl⟩, hγxS⟩
        exact ⟨x, ⟨hxF, ⟨(γ : G) * x, hγxS, by simp⟩⟩, rfl⟩
    have hdisj_inter :
        Pairwise fun γ₁ γ₂ : Γ ↦ Disjoint ((γ₁ • F) ∩ S) ((γ₂ • F) ∩ S) :=
      fun γ₁ γ₂ hne ↦ (hF_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hmeas_inter : ∀ γ : Γ, MeasurableSet ((γ • F) ∩ S) := fun γ ↦
      (hF_meas.const_smul γ).inter hS_meas
    calc μ F
        ≤ μ (⋃ γ : Γ, F ∩ (γ : G)⁻¹ • S) := measure_mono hF_sub
      _ ≤ ∑' γ : Γ, μ (F ∩ (γ : G)⁻¹ • S) := measure_iUnion_le _
      _ = ∑' γ : Γ, μ ((γ • F) ∩ S) := by
          refine tsum_congr fun γ ↦ ?_
          rw [← hsmul_inter γ, measure_smul]
      _ = μ (⋃ γ : Γ, (γ • F) ∩ S) := (measure_iUnion hdisj_inter hmeas_inter).symm
      _ ≤ μ S := measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
  have hcov_ne_top : covolume Γ G μ ≠ ⊤ := by
    rw [hF.covolume_eq_volume μ]
    exact ne_top_of_le_ne_top hS_ne hF_le
  exact (Subgroup.isMeasureLattice_iff Γ μ).mpr
    ⟨inferInstance, inferInstance, hfd, hcov_pos.ne', hcov_ne_top⟩

/-! ### 2. Left-invariant measure on $\mathrm{GL}_n^+(\mathbb{R})$ and $\mathrm{SL}_n(\mathbb{Z})$
-/

private lemma locallyCompactSpace_sl (n : ℕ) : LocallyCompactSpace SL(n, ℝ) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) := Pi.locallyCompactSpace_of_finite
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

private lemma secondCountableTopology_sl (n : ℕ) : SecondCountableTopology SL(n, ℝ) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.secondCountableTopology

private def mulLeftLin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → Fin n → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun A i j := (B * Matrix.of A) i j
  map_add' A C := by
    funext i j
    simp only [Pi.add_apply]
    change (B * (Matrix.of A + Matrix.of C)) i j = (B * Matrix.of A) i j + (B * Matrix.of C) i j
    rw [Matrix.mul_add, Matrix.add_apply]
  map_smul' c A := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    change (B * (c • Matrix.of A)) i j = c * (B * Matrix.of A) i j
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]

private lemma det_mulLeftLin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.det (mulLeftLin B) = B.det ^ n := by
  let e : (Fin n → Fin n → ℝ) ≃ₗ[ℝ] (Fin n → Fin n → ℝ) :=
    { toFun := fun A j i ↦ A i j
      invFun := fun A i j ↦ A j i
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hconj : e.toLinearMap.comp ((mulLeftLin B).comp e.symm.toLinearMap) =
      LinearMap.pi fun j : Fin n ↦ (Matrix.mulVecLin B).comp (LinearMap.proj j) := by
    ext A j i
    simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
      LinearMap.pi_apply, LinearMap.proj_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      mulLeftLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply, Matrix.of_apply, e,
      LinearEquiv.coe_symm_mk]
  have hdet := LinearMap.det_conj (mulLeftLin B) e
  rw [hconj, LinearMap.det_pi] at hdet
  rw [← hdet]
  simp

private def posDetSet (n : ℕ) : Set (Fin n → Fin n → ℝ) :=
  {A | 0 < (Matrix.of A).det}

private lemma continuous_det_of (n : ℕ) :
    Continuous (fun A : Fin n → Fin n → ℝ ↦ (Matrix.of A).det) :=
  Continuous.matrix_det (continuous_matrix fun i j ↦ continuous_apply_apply i j)

private lemma continuous_det_matrix (n : ℕ) :
    Continuous (Matrix.det : Matrix (Fin n) (Fin n) ℝ → ℝ) :=
  continuous_id.matrix_det

private lemma isOpen_posDetSet (n : ℕ) : IsOpen (posDetSet n) :=
  isOpen_lt continuous_const (continuous_det_of n)

private noncomputable def glPosHaar (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  (volume.restrict (posDetSet n)).withDensity
    (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹))

private lemma glPosHaar_preimage_mulLeft {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : 0 < B.det) {E : Set (Fin n → Fin n → ℝ)} (hE : MeasurableSet E) :
    glPosHaar n (mulLeftLin B ⁻¹' E) = glPosHaar n E := by
  have hL_cont : Continuous (mulLeftLin B) := LinearMap.continuous_of_finiteDimensional _
  have hL_meas : Measurable (mulLeftLin B) := hL_cont.measurable
  have hdet_pos : 0 < LinearMap.det (mulLeftLin B) := by
    rw [det_mulLeftLin]; exact pow_pos hB n
  have hmap_vol : Measure.map (mulLeftLin B) (volume : Measure (Fin n → Fin n → ℝ)) =
      ENNReal.ofReal ((B.det ^ n)⁻¹) • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_pos.ne', det_mulLeftLin,
      abs_of_pos (inv_pos.mpr (pow_pos hB n))]
  have hdens_meas : Measurable (fun A : Fin n → Fin n → ℝ ↦
      ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)) :=
    (((continuous_det_of n).measurable.pow_const n).inv).ennreal_ofReal
  have hpre_pos : mulLeftLin B ⁻¹' posDetSet n = posDetSet n := by
    ext A
    change 0 < (B * Matrix.of A).det ↔ 0 < (Matrix.of A).det
    rw [Matrix.det_mul]
    exact mul_pos_iff_of_pos_left hB
  let g : (Fin n → Fin n → ℝ) → ℝ≥0∞ :=
    (posDetSet n ∩ E).indicator (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹))
  have hg_meas : Measurable g :=
    hdens_meas.indicator ((isOpen_posDetSet n).measurableSet.inter hE)
  have hcomp : ∀ A : Fin n → Fin n → ℝ,
      g (mulLeftLin B A) = ENNReal.ofReal ((B.det ^ n)⁻¹) *
        (posDetSet n ∩ mulLeftLin B ⁻¹' E).indicator
          (fun A ↦ ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)) A := fun A ↦ by
    dsimp only [g]
    by_cases hA : A ∈ posDetSet n ∩ mulLeftLin B ⁻¹' E
    · have hLA : mulLeftLin B A ∈ posDetSet n ∩ E :=
        ⟨by rw [← hpre_pos] at hA; exact hA.1, hA.2⟩
      rw [Set.indicator_of_mem hLA, Set.indicator_of_mem hA,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos hB n).le)]
      congr 1
      change (((B * Matrix.of A).det) ^ n)⁻¹ = (B.det ^ n)⁻¹ * ((Matrix.of A).det ^ n)⁻¹
      rw [Matrix.det_mul, mul_pow, mul_inv]
    · have hLA : mulLeftLin B A ∉ posDetSet n ∩ E := fun h ↦
        hA ⟨by rw [← hpre_pos]; exact h.1, h.2⟩
      rw [Set.indicator_of_notMem hLA, Set.indicator_of_notMem hA, mul_zero]
  have hlint_eq : ∫⁻ A, g (mulLeftLin B A) ∂volume =
      ENNReal.ofReal ((B.det ^ n)⁻¹) * ∫⁻ C, g C ∂volume := by
    rw [← lintegral_map hg_meas hL_meas, hmap_vol, lintegral_smul_measure, smul_eq_mul]
  have hlhs : ∫⁻ A, g (mulLeftLin B A) ∂volume =
      ENNReal.ofReal ((B.det ^ n)⁻¹) * glPosHaar n (mulLeftLin B ⁻¹' E) := by
    simp_rw [hcomp]
    rw [lintegral_const_mul _ (hdens_meas.indicator
      ((isOpen_posDetSet n).measurableSet.inter (hL_meas hE))),
      glPosHaar, withDensity_apply _ (hL_meas hE),
      Measure.restrict_restrict (hL_meas hE),
      ← lintegral_indicator ((hL_meas hE).inter (isOpen_posDetSet n).measurableSet),
      Set.inter_comm]
  have hrhs : ∫⁻ C, g C ∂volume = glPosHaar n E := by
    rw [glPosHaar, withDensity_apply _ hE, Measure.restrict_restrict hE,
      ← lintegral_indicator (hE.inter (isOpen_posDetSet n).measurableSet), Set.inter_comm]
  rw [hlhs, hrhs] at hlint_eq
  have hc_ne0 : ENNReal.ofReal ((B.det ^ n)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hB n))).ne'
  exact (ENNReal.mul_right_inj hc_ne0 ENNReal.ofReal_ne_top).mp hlint_eq

private def posRealSubgroup : Subgroup ℝˣ where
  carrier := {u : ℝˣ | (0 : ℝ) < (u : ℝ)}
  mul_mem' {a b} ha hb := by
    change (0 : ℝ) < ((a * b : ℝˣ) : ℝ)
    rw [Units.val_mul]
    exact mul_pos ha hb
  one_mem' := by
    change (0 : ℝ) < ((1 : ℝˣ) : ℝ)
    simp
  inv_mem' {a} ha := by
    change (0 : ℝ) < ((a⁻¹ : ℝˣ) : ℝ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr ha

private lemma mem_posRealSubgroup_iff (u : ℝˣ) :
    u ∈ posRealSubgroup ↔ (0 : ℝ) < (u : ℝ) :=
  Iff.rfl

private lemma posRealSubgroup_pos (u : posRealSubgroup) : (0 : ℝ) < (u.val : ℝ) :=
  (mem_posRealSubgroup_iff u.val).mp u.property

private lemma isInducing_posRealVal :
    IsInducing (fun u : posRealSubgroup ↦ (u.val : ℝ)) := by
  let f : posRealSubgroup → ℝ := fun u ↦ (u.val : ℝ)
  have hf_cont : Continuous f := Units.continuous_val.comp continuous_subtypeVal
  let invR : ℝ → ℝ × ℝᵐᵒᵖ := fun x ↦ (x, MulOpposite.op x⁻¹)
  have hcomp : (fun u : posRealSubgroup ↦ Units.embedProduct ℝ u.val) = invR ∘ f := by
    funext u
    apply Prod.ext
    · rfl
    · apply MulOpposite.unop_injective
      exact Units.val_inv_eq_inv_val u.val
  have hEmb_ind : IsInducing (fun u : posRealSubgroup ↦ Units.embedProduct ℝ u.val) :=
    Units.isInducing_embedProduct.comp IsInducing.subtypeVal
  have hinv_cont : ContinuousOn invR (Set.range f) := by
    refine ContinuousOn.prodMk continuousOn_id (MulOpposite.continuous_op.comp_continuousOn ?_)
    refine continuousOn_inv₀.mono fun x hx ↦ ?_
    rcases hx with ⟨u, rfl⟩
    exact (posRealSubgroup_pos u).ne'
  rw [isInducing_iff_nhds]
  intro u
  refine le_antisymm hf_cont.continuousAt.tendsto.le_comap ?_
  have h1 : nhds u = comap (invR ∘ f) (nhds (invR (f u))) := by
    have hpt : Units.embedProduct ℝ u.val = invR (f u) := congrFun hcomp u
    rw [← hcomp, ← hpt]
    exact hEmb_ind.nhds_eq_comap u
  rw [h1, ← Filter.comap_comap]
  have hmem : Set.range f ∈ nhds (f u) := by
    refine Filter.mem_of_superset (isOpen_Ioi.mem_nhds (posRealSubgroup_pos u)) fun x hx ↦ ?_
    have hx' : (0 : ℝ) < x := hx
    exact ⟨⟨Units.mk0 x hx'.ne', (mem_posRealSubgroup_iff _).mpr (by simpa using hx')⟩, rfl⟩
  have hcontAt : ContinuousAt invR (f u) := hinv_cont.continuousAt hmem
  exact Filter.comap_mono hcontAt.tendsto.le_comap

private lemma borelSpace_posRealSubgroup : BorelSpace posRealSubgroup := by
  refine ⟨?_⟩
  change (inferInstance : MeasurableSpace posRealSubgroup) = borel posRealSubgroup
  have hms : (inferInstance : MeasurableSpace posRealSubgroup) =
      MeasurableSpace.comap (fun u : posRealSubgroup ↦ (u.val : ℝ)) inferInstance := by
    change MeasurableSpace.comap Subtype.val (MeasurableSpace.comap Units.val inferInstance) = _
    rw [MeasurableSpace.comap_comp]
    rfl
  rw [hms, BorelSpace.measurable_eq (α := ℝ), ← borel_comap,
    ← isInducing_posRealVal.eq_induced]

private lemma locallyCompactSpace_posRealSubgroup : LocallyCompactSpace posRealSubgroup := by
  have : LocallyCompactSpace ℝˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have hcar : (posRealSubgroup : Set ℝˣ) = {u : ℝˣ | (0 : ℝ) < (u : ℝ)} := by
    ext u; exact mem_posRealSubgroup_iff u
  have hopen : IsOpen (posRealSubgroup : Set ℝˣ) := by
    rw [hcar]
    exact isOpen_lt continuous_const Units.continuous_val
  exact hopen.locallyCompactSpace

private def coneMap (n : ℕ) (p : posRealSubgroup × SL(n, ℝ)) : Fin n → Fin n → ℝ :=
  fun i j ↦ (p.1.val : ℝ) * p.2.val i j

private lemma coneMap_mul {n : ℕ} (p q : posRealSubgroup × SL(n, ℝ)) :
    coneMap n (p * q) = mulLeftLin (Matrix.of (coneMap n p)) (coneMap n q) := by
  funext i j
  simp only [coneMap, mulLeftLin, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_mul, Prod.snd_mul,
    Subgroup.coe_mul, Units.val_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma coneMap_mem_posDetSet {n : ℕ} (p : posRealSubgroup × SL(n, ℝ)) :
    coneMap n p ∈ posDetSet n := by
  change 0 < (Matrix.of (coneMap n p)).det
  have hmat : Matrix.of (coneMap n p) = (p.1.val : ℝ) • p.2.val := by ext i j; rfl
  rw [hmat, Matrix.det_smul, Fintype.card_fin, p.2.property, mul_one]
  exact pow_pos (posRealSubgroup_pos p.1) n

private lemma isOpenEmbedding_coneMap {n : ℕ} (hn : 1 ≤ n) :
    IsOpenEmbedding (coneMap n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let toSub : posRealSubgroup × SL(n, ℝ) → posDetSet n := fun p ↦
    ⟨coneMap n p, coneMap_mem_posDetSet p⟩
  let invSub : posDetSet n → posRealSubgroup × SL(n, ℝ) := fun A ↦
    let t : ℝ := (Matrix.of A.val).det ^ (n : ℝ)⁻¹
    have ht_pos : 0 < t := Real.rpow_pos_of_pos A.property _
    have ht_pow : t ^ n = (Matrix.of A.val).det := by
      rw [← Real.rpow_natCast t n, ← Real.rpow_mul A.property.le, inv_mul_cancel₀ hn_pos.ne',
        Real.rpow_one]
    (⟨Units.mk0 t ht_pos.ne', (mem_posRealSubgroup_iff _).mpr (by simpa using ht_pos)⟩,
     ⟨t⁻¹ • Matrix.of A.val, by
       rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ht_pow, inv_mul_cancel₀ A.property.ne']⟩)
  have hsl_val_cont : Continuous (fun g : SL(n, ℝ) ↦ g.val) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous
  have hto_cont : Continuous toSub := Continuous.subtype_mk
    (continuous_pi fun i ↦ continuous_pi fun j ↦
      ((Units.continuous_val.comp continuous_subtypeVal).comp continuous_fst).mul
        (((continuous_apply j).comp ((continuous_apply i).comp hsl_val_cont)).comp
          continuous_snd)) _
  have ht_cont : Continuous (fun A : posDetSet n ↦ (Matrix.of A.val).det ^ (n : ℝ)⁻¹) :=
    ((continuous_det_of n).comp continuous_subtypeVal).rpow_const fun A ↦ Or.inl A.property.ne'
  have hinv_cont : Continuous invSub := by
    refine Continuous.prodMk ?_ ?_
    · rw [isInducing_posRealVal.continuous_iff]
      exact ht_cont
    · refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      have h1 : Continuous (fun A : posDetSet n ↦ ((Matrix.of A.val).det ^ (n : ℝ)⁻¹)⁻¹) :=
        ht_cont.inv₀ fun A ↦ (Real.rpow_pos_of_pos A.property _).ne'
      exact h1.mul ((continuous_apply_apply i j).comp continuous_subtypeVal)
  have hleft : LeftInverse invSub toSub := fun ⟨u, g⟩ ↦ by
    have hu_pos : 0 < (u.val : ℝ) := posRealSubgroup_pos u
    have hdet : (Matrix.of (coneMap n (u, g))).det = (u.val : ℝ) ^ n := by
      have hmat : Matrix.of (coneMap n (u, g)) = (u.val : ℝ) • g.val := by ext i j; rfl
      rw [hmat, Matrix.det_smul, Fintype.card_fin, g.property, mul_one]
    have ht : (Matrix.of (coneMap n (u, g))).det ^ (n : ℝ)⁻¹ = (u.val : ℝ) := by
      rw [hdet, ← Real.rpow_natCast (u.val : ℝ) n, ← Real.rpow_mul hu_pos.le,
        mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    apply Prod.ext
    · exact Subtype.ext (Units.ext (by simpa [invSub, toSub] using ht))
    · apply Subtype.ext; ext i j
      simp only [invSub, toSub, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, coneMap, ht,
        inv_mul_cancel_left₀ hu_pos.ne']
  have hright : RightInverse invSub toSub := fun A ↦ by
    apply Subtype.ext; funext i j
    have ht_pos : 0 < (Matrix.of A.val).det ^ (n : ℝ)⁻¹ := Real.rpow_pos_of_pos A.property _
    simp only [toSub, invSub, coneMap, Units.val_mk0, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, mul_inv_cancel_left₀ ht_pos.ne']
  let e : (posRealSubgroup × SL(n, ℝ)) ≃ₜ posDetSet n :=
    { toFun := toSub
      invFun := invSub
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hto_cont
      continuous_invFun := hinv_cont }
  exact (isOpen_posDetSet n).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

private lemma exists_haar_sl_siegel_ne_top {n : ℕ} (hn : 1 ≤ n) :
    ∃ (μSL : Measure SL(n, ℝ)),
      μSL.IsHaarMeasure ∧ μSL.Regular ∧ μSL (siegelLeftSet n) ≠ ⊤ ∧
        (specialLinearIntSubgroup n).IsMeasureLattice μSL := by
  have : LocallyCompactSpace SL(n, ℝ) := locallyCompactSpace_sl n
  have : SecondCountableTopology SL(n, ℝ) := secondCountableTopology_sl n
  have : BorelSpace posRealSubgroup := borelSpace_posRealSubgroup
  have : LocallyCompactSpace posRealSubgroup := locallyCompactSpace_posRealSubgroup
  have : SecondCountableTopology posRealSubgroup := isInducing_posRealVal.secondCountableTopology
  have hΦ_open : IsOpenEmbedding (coneMap n) := isOpenEmbedding_coneMap hn
  have hΦ_me : MeasurableEmbedding (coneMap n) := hΦ_open.measurableEmbedding
  let μSL : Measure SL(n, ℝ) := Measure.haar
  let μR : Measure posRealSubgroup := Measure.haar
  let μProd : Measure (posRealSubgroup × SL(n, ℝ)) := μR.prod μSL
  let μH : Measure (posRealSubgroup × SL(n, ℝ)) := (glPosHaar n).comap (coneMap n)
  have hμH_apply : ∀ {E : Set (posRealSubgroup × SL(n, ℝ))}, MeasurableSet E →
      μH E = glPosHaar n (coneMap n '' E) := fun hE ↦
    Measure.comap_apply (coneMap n) hΦ_me.injective hΦ_me.measurableSet_image' _ hE
  have hμH_inv : μH.IsMulLeftInvariant := by
    refine ⟨fun x ↦ ?_⟩
    ext E hE
    rw [Measure.map_apply (continuous_const_mul x).measurable hE,
      hμH_apply ((continuous_const_mul x).measurable hE), hμH_apply hE]
    have hB_pos : 0 < (Matrix.of (coneMap n x)).det := coneMap_mem_posDetSet x
    have hpre_eq : coneMap n '' ((x * ·) ⁻¹' E) =
        mulLeftLin (Matrix.of (coneMap n x)) ⁻¹' (coneMap n '' E) := by
      ext A
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨x * y, hy, coneMap_mul x y⟩
      · rintro ⟨z, hz, hAz⟩
        have hA_pos : A ∈ posDetSet n := by
          have hdet_mul : (Matrix.of (coneMap n x)).det * (Matrix.of A).det =
              (Matrix.of (coneMap n z)).det := by
            rw [← Matrix.det_mul]
            exact congrArg (fun M : Fin n → Fin n → ℝ ↦ (Matrix.of M).det) hAz.symm
          have hz_pos : 0 < (Matrix.of (coneMap n z)).det := coneMap_mem_posDetSet z
          have : 0 < (Matrix.of (coneMap n x)).det * (Matrix.of A).det := hdet_mul.symm ▸ hz_pos
          exact (mul_pos_iff_of_pos_left hB_pos).mp this
        have hrange : Set.range (coneMap n) = posDetSet n := by
          ext M
          constructor
          · rintro ⟨p, rfl⟩; exact coneMap_mem_posDetSet p
          · intro hM
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            let t : ℝ := (Matrix.of M).det ^ (n : ℝ)⁻¹
            have ht_pos : 0 < t := Real.rpow_pos_of_pos hM _
            have ht_pow : t ^ n = (Matrix.of M).det := by
              rw [← Real.rpow_natCast t n, ← Real.rpow_mul hM.le,
                inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
            refine ⟨(⟨Units.mk0 t ht_pos.ne',
                (mem_posRealSubgroup_iff _).mpr (by simpa using ht_pos)⟩,
              ⟨t⁻¹ • Matrix.of M, by
                rw [Matrix.det_smul, Fintype.card_fin, inv_pow, ht_pow,
                  inv_mul_cancel₀ hM.ne']⟩), ?_⟩
            funext i j
            simp [coneMap, smul_eq_mul, mul_inv_cancel_left₀ ht_pos.ne']
        rcases (hrange ▸ hA_pos : A ∈ Set.range (coneMap n)) with ⟨y, rfl⟩
        have heq : coneMap n (x * y) = coneMap n z := by rw [coneMap_mul, hAz]
        have hxy : x * y = z := hΦ_me.injective heq
        exact ⟨y, hxy ▸ hz, rfl⟩
    rw [hpre_eq, glPosHaar_preimage_mulLeft _ hB_pos (hΦ_me.measurableSet_image' hE)]
  have hμH_fin : IsFiniteMeasureOnCompacts μH := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [hμH_apply hK.measurableSet, glPosHaar,
      withDensity_apply _ (hΦ_me.measurableSet_image' hK.measurableSet)]
    have hK_img : IsCompact (coneMap n '' K) := hK.image hΦ_open.continuous
    have hK_sub : coneMap n '' K ⊆ posDetSet n := by
      rintro _ ⟨p, _, rfl⟩; exact coneMap_mem_posDetSet p
    have hf_cont : ContinuousOn (fun A : Fin n → Fin n → ℝ ↦ ((Matrix.of A).det ^ n)⁻¹)
        (coneMap n '' K) := by
      refine ContinuousOn.inv₀ (((continuous_det_of n).continuousOn).pow n) fun A hA ↦ ?_
      exact pow_ne_zero n (hK_sub hA).ne'
    obtain ⟨M, hM⟩ := hK_img.exists_bound_of_continuousOn hf_cont
    have hle : ∫⁻ A in coneMap n '' K, ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)
        ∂(volume.restrict (posDetSet n)) ≤ ENNReal.ofReal M * volume (coneMap n '' K) := by
      calc ∫⁻ A in coneMap n '' K, ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)
            ∂(volume.restrict (posDetSet n))
          ≤ ∫⁻ _ in coneMap n '' K, ENNReal.ofReal M ∂(volume.restrict (posDetSet n)) := by
            refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
            filter_upwards with A hA
            exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by simpa using hM A hA))
        _ = ENNReal.ofReal M * (volume.restrict (posDetSet n)) (coneMap n '' K) :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal M * volume (coneMap n '' K) :=
            mul_le_mul_right (Measure.restrict_le_self _) _
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_img.measure_lt_top)
  have hμH_open : Measure.IsOpenPosMeasure μH := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    rw [hμH_apply hU.measurableSet, glPosHaar,
      withDensity_apply _ (hΦ_open.isOpenMap U hU).measurableSet]
    obtain ⟨p₀, hp₀⟩ := hUne
    let A₀ := coneMap n p₀
    have hA₀_pos : 0 < ((Matrix.of A₀).det ^ n)⁻¹ :=
      inv_pos.mpr (pow_pos (coneMap_mem_posDetSet p₀) n)
    let c : ℝ := ((Matrix.of A₀).det ^ n)⁻¹ / 2
    have hc_pos : 0 < c := half_pos hA₀_pos
    let V : Set (Fin n → Fin n → ℝ) :=
      (coneMap n '' U) ∩ {A | c < ((Matrix.of A).det ^ n)⁻¹}
    have hV_sub : V ⊆ coneMap n '' U := Set.inter_subset_left
    have hV_sub_pos : V ⊆ posDetSet n := by
      rintro A ⟨⟨p, _, rfl⟩, _⟩; exact coneMap_mem_posDetSet p
    have hV_open : IsOpen V := by
      have hopen1 : IsOpen (coneMap n '' U) := hΦ_open.isOpenMap U hU
      have hopen2 : IsOpen (posDetSet n ∩ {A | c < ((Matrix.of A).det ^ n)⁻¹}) := by
        have hcont : ContinuousOn (fun A : Fin n → Fin n → ℝ ↦ ((Matrix.of A).det ^ n)⁻¹)
            (posDetSet n) :=
          ContinuousOn.inv₀ ((continuous_det_of n).continuousOn.pow n) fun A hA ↦
            pow_ne_zero n hA.ne'
        exact hcont.isOpen_inter_preimage (isOpen_posDetSet n) isOpen_Ioi
      have hV_eq : V = (coneMap n '' U) ∩
          (posDetSet n ∩ {A | c < ((Matrix.of A).det ^ n)⁻¹}) := by
        ext A; simp only [V, Set.mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hV_sub_pos ⟨h1, h2⟩, h2⟩,
          fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [hV_eq]; exact hopen1.inter hopen2
    have hV_ne : V.Nonempty := ⟨A₀, ⟨p₀, hp₀, rfl⟩, by
      change c < ((Matrix.of A₀).det ^ n)⁻¹
      dsimp only [c]; linarith⟩
    have hV_pos : 0 < ENNReal.ofReal c * volume V :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' (hV_open.measure_pos volume hV_ne).ne'
    refine ne_of_gt (lt_of_lt_of_le hV_pos ?_)
    calc ENNReal.ofReal c * volume V
        = ENNReal.ofReal c * (volume.restrict (posDetSet n)) V := by
          rw [Measure.restrict_apply hV_open.measurableSet, Set.inter_eq_left.mpr hV_sub_pos]
      _ = ∫⁻ _ in V, ENNReal.ofReal c ∂(volume.restrict (posDetSet n)) :=
          (setLIntegral_const V (ENNReal.ofReal c)).symm
      _ ≤ ∫⁻ A in V, ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)
            ∂(volume.restrict (posDetSet n)) := by
          refine setLIntegral_mono_ae ?_ (Filter.Eventually.of_forall fun A hA ↦
            ENNReal.ofReal_le_ofReal hA.2.le)
          exact (((continuous_det_of n).measurable.pow_const n).inv).ennreal_ofReal.aemeasurable
      _ ≤ ∫⁻ A in coneMap n '' U, ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹)
            ∂(volume.restrict (posDetSet n)) := lintegral_mono_set hV_sub
  have : μH.IsHaarMeasure := ⟨⟩
  have hμH_eq : μH = Measure.haarScalarFactor μH μProd • μProd :=
    Measure.isMulLeftInvariant_eq_smul μH μProd
  have hc_pos : 0 < Measure.haarScalarFactor μH μProd :=
    Measure.haarScalarFactor_pos_of_isHaarMeasure μH μProd
  let J : Set posRealSubgroup :=
    {u : posRealSubgroup | (1 / 2 : ℝ) < (u.val : ℝ) ∧ (u.val : ℝ) < 1}
  have hJ_open : IsOpen J :=
    (isOpen_lt continuous_const (Units.continuous_val.comp continuous_subtypeVal)).inter
      (isOpen_lt (Units.continuous_val.comp continuous_subtypeVal) continuous_const)
  have hJ_ne : J.Nonempty :=
    ⟨⟨Units.mk0 (3 / 4 : ℝ) (by norm_num),
      (mem_posRealSubgroup_iff _).mpr (by norm_num)⟩, by norm_num, by norm_num⟩
  have hJ_pos : 0 < μR J := hJ_open.measure_pos μR hJ_ne
  let annulus : Set (Fin n → Fin n → ℝ) :=
    {A : Fin n → Fin n → ℝ |
      ∃ t ∈ Icc ((1 : ℝ) / 2) 1, ∃ g ∈ siegelLeftSet n, Matrix.of A = t • g.val}
  have himg_sub : coneMap n '' (J ×ˢ siegelLeftSet n) ⊆ annulus := by
    rintro A ⟨⟨u, g⟩, ⟨hu, hg⟩, rfl⟩
    exact ⟨(u.val : ℝ), ⟨hu.1.le, hu.2.le⟩, g, hg, by ext i j; rfl⟩
  have hS_meas : MeasurableSet (siegelLeftSet n) := (isOpen_siegelLeftSet n).measurableSet
  have hμH_fin_JS : μH (J ×ˢ siegelLeftSet n) < ⊤ := by
    rw [hμH_apply (hJ_open.measurableSet.prod hS_meas), glPosHaar,
      withDensity_apply _ (hΦ_me.measurableSet_image' (hJ_open.measurableSet.prod hS_meas))]
    have hbd : ∀ A ∈ coneMap n '' (J ×ˢ siegelLeftSet n),
        ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹) ≤ ENNReal.ofReal ((2 : ℝ) ^ (n * n)) := by
      rintro A ⟨⟨u, g⟩, ⟨hu, _⟩, rfl⟩
      refine ENNReal.ofReal_le_ofReal ?_
      have hmat : Matrix.of (coneMap n (u, g)) = (u.val : ℝ) • g.val := by ext i j; rfl
      rw [hmat, Matrix.det_smul, Fintype.card_fin, g.property, mul_one, ← pow_mul]
      have hhalf_le : ((1 / 2 : ℝ) ^ (n * n)) ≤ (u.val : ℝ) ^ (n * n) :=
        pow_le_pow_left₀ (by norm_num) hu.1.le _
      have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n * n) := pow_pos (by norm_num) _
      calc ((u.val : ℝ) ^ (n * n))⁻¹ ≤ ((1 / 2 : ℝ) ^ (n * n))⁻¹ :=
            inv_anti₀ hhalf_pos hhalf_le
        _ = (2 : ℝ) ^ (n * n) := by rw [one_div, inv_pow, inv_inv]
    calc ∫⁻ A in coneMap n '' (J ×ˢ siegelLeftSet n),
            ENNReal.ofReal (((Matrix.of A).det ^ n)⁻¹) ∂(volume.restrict (posDetSet n))
        ≤ ∫⁻ _ in coneMap n '' (J ×ˢ siegelLeftSet n),
            ENNReal.ofReal ((2 : ℝ) ^ (n * n)) ∂(volume.restrict (posDetSet n)) :=
          setLIntegral_mono_ae measurable_const.aemeasurable (Filter.Eventually.of_forall hbd)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (n * n)) *
            (volume.restrict (posDetSet n)) (coneMap n '' (J ×ˢ siegelLeftSet n)) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (n * n)) * volume annulus :=
          mul_le_mul_right ((Measure.restrict_le_self _).trans (measure_mono himg_sub)) _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_annulus_siegelLeftSet_lt_top n)
  have hS_ne_top : μSL (siegelLeftSet n) ≠ ⊤ := by
    intro htop
    have hprod_top : μH (J ×ˢ siegelLeftSet n) = ⊤ := by
      rw [hμH_eq, smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.prod_prod, htop,
        ENNReal.mul_top hJ_pos.ne', ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc_pos.ne')]
    exact hμH_fin_JS.ne hprod_top
  have : DiscreteTopology (specialLinearIntSubgroup n) :=
    discreteTopology_specialLinearIntSubgroup n
  have : Countable (Matrix (Fin n) (Fin n) ℤ) :=
    inferInstanceAs (Countable (Fin n → Fin n → ℤ))
  have : Countable SL(n, ℤ) := Subtype.val_injective.countable
  have hcount_set : (specialLinearIntSubgroup n : Set SL(n, ℝ)).Countable := by
    rw [specialLinearIntSubgroup_def, MonoidHom.coe_range]
    exact Set.countable_range (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))
  have : Countable (specialLinearIntSubgroup n) := hcount_set.to_subtype
  refine ⟨μSL, inferInstance, inferInstance, hS_ne_top, ?_⟩
  exact isMeasureLattice_of_exists_finite_cover hS_meas hS_ne_top
    (exists_slInt_mul_mem_siegelLeftSet hn)

/-- **Borel–Harish-Chandra theorem for $\mathrm{SL}_n(\mathbb{Z})$.**
For every $n \ge 1$, $\mathrm{SL}_n(\mathbb{R})$ admits a regular left Haar measure
$\mu_{\mathrm{SL}}$ for which `Dynamics.specialLinearIntSubgroup n` is a finite-covolume measure
lattice. -/
theorem borelHarishChandra_specialLinearIntLattice {n : ℕ} (hn : 1 ≤ n) :
    ∃ (μSL : Measure SL(n, ℝ)),
      μSL.IsHaarMeasure ∧ μSL.Regular ∧
        (specialLinearIntSubgroup n).IsMeasureLattice μSL := by
  obtain ⟨μSL, hHaar, hReg, _, hLat⟩ := exists_haar_sl_siegel_ne_top hn
  exact ⟨μSL, hHaar, hReg, hLat⟩

/-! ### 3. Descent from $\mathrm{SL}_n(\mathbb{R})$ to $\mathrm{PGL}_n(\mathbb{R})$ -/

private lemma countable_pglIntSubgroup (n : ℕ) : Countable (pglIntSubgroup n) := by
  have : Countable (Matrix (Fin n) (Fin n) ℤ) :=
    inferInstanceAs (Countable (Fin n → Fin n → ℤ))
  have : Countable (GL (Fin n) ℤ) := Units.val_injective.countable
  have : Countable PGL(n, ℤ) := Matrix.ProjGenLinGroup.mk_surjective.countable
  exact (Set.countable_range (Matrix.ProjGenLinGroup.map (Int.castRingHom ℝ) :
    PGL(n, ℤ) → PGL(n, ℝ))).to_subtype

private lemma borelHarishChandra_pglIntLattice_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n)
    [MeasurableSpace PGL(n, ℝ)] [BorelSpace PGL(n, ℝ)]
    {μSL : Measure SL(n, ℝ)} [μSL.IsHaarMeasure] [μSL.Regular]
    (hS_ne_top : μSL (siegelLeftSet n) ≠ ⊤) :
    ∃ (μ : Measure PGL(n, ℝ)),
      μ.IsHaarMeasure ∧ μ.Regular ∧ (pglIntSubgroup n).IsMeasureLattice μ := by
  have : LocallyCompactSpace SL(n, ℝ) := locallyCompactSpace_sl n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let sgn : ℝ → ℝ := fun d ↦ if 0 < d then 1 else -1
  let scl : ℝ → ℝ := fun d ↦ sgn d * |d| ^ (-(n : ℝ)⁻¹)
  have hsgn_mul : ∀ {a b : ℝ}, a ≠ 0 → b ≠ 0 → sgn (a * b) = sgn a * sgn b := by
    intro a b ha hb
    rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
    · have hab : 0 < a * b := mul_pos_of_neg_of_neg ha' hb'
      simp [sgn, hab, not_lt.mpr ha'.le, not_lt.mpr hb'.le]
    · have hab : a * b < 0 := mul_neg_of_neg_of_pos ha' hb'
      simp [sgn, not_lt.mpr hab.le, not_lt.mpr ha'.le, hb']
    · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha' hb'
      simp [sgn, not_lt.mpr hab.le, ha', not_lt.mpr hb'.le]
    · have hab : 0 < a * b := mul_pos ha' hb'
      simp [sgn, hab, ha', hb']
  have hscl_mul : ∀ {a b : ℝ}, a ≠ 0 → b ≠ 0 → scl (a * b) = scl a * scl b := by
    intro a b ha hb
    dsimp only [scl]
    rw [hsgn_mul ha hb, abs_mul, Real.mul_rpow (abs_nonneg a) (abs_nonneg b)]
    ring
  have hscl_pow : ∀ {d : ℝ}, d ≠ 0 → scl d ^ n * d = 1 := by
    intro d hd
    dsimp only [scl]
    rw [mul_pow, ← Real.rpow_natCast (|d| ^ _) n, ← Real.rpow_mul (abs_nonneg d),
      neg_mul, inv_mul_cancel₀ hn_pos.ne', Real.rpow_neg_one]
    rcases lt_or_gt_of_ne hd with hd' | hd'
    · simp only [sgn, not_lt.mpr hd'.le, ↓reduceIte, hodd.neg_one_pow, abs_of_neg hd']
      field_simp [hd]
    · simp only [sgn, hd', ↓reduceIte, one_pow, one_mul, abs_of_pos hd']
      exact inv_mul_cancel₀ hd
  let φ : GL (Fin n) ℝ →* SL(n, ℝ) :=
    { toFun := fun A ↦ ⟨scl A.det.val • A.val, by
        rw [Matrix.det_smul, Fintype.card_fin]
        simpa [Matrix.GeneralLinearGroup.val_det_apply] using hscl_pow A.det.ne_zero⟩
      map_one' := by
        apply Subtype.ext
        change scl (1 : GL (Fin n) ℝ).det.val • (1 : Matrix (Fin n) (Fin n) ℝ) = 1
        simp [scl, sgn]
      map_mul' := fun A B ↦ by
        apply Subtype.ext
        change scl (A * B).det.val • (A.val * B.val) =
          (scl A.det.val • A.val) * (scl B.det.val • B.val)
        rw [map_mul, Units.val_mul, hscl_mul A.det.ne_zero B.det.ne_zero,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul] }
  have hφ_scalar : φ.comp (Matrix.GeneralLinearGroup.scalar (Fin n)) = 1 := by
    ext u i j
    change (scl (Matrix.GeneralLinearGroup.scalar (Fin n) u).det.val •
      (Matrix.GeneralLinearGroup.scalar (Fin n) u).val) i j =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j
    have hdet_u : (Matrix.GeneralLinearGroup.scalar (Fin n) u).det.val = (u : ℝ) ^ n := by
      simp
    have hu : (u : ℝ) ≠ 0 := u.ne_zero
    have hscl_u : scl ((u : ℝ) ^ n) = (u : ℝ)⁻¹ := by
      dsimp only [scl]
      rw [abs_pow, ← Real.rpow_natCast |↑u| n, ← Real.rpow_mul (abs_nonneg _),
        mul_neg, mul_inv_cancel₀ hn_pos.ne', Real.rpow_neg_one]
      rcases lt_or_gt_of_ne hu with hu' | hu'
      · have hneg : (u : ℝ) ^ n < 0 := hodd.pow_neg hu'
        simp only [sgn, not_lt.mpr hneg.le, ↓reduceIte, abs_of_neg hu', inv_neg, neg_mul,
          one_mul, neg_neg]
      · have hpos : 0 < (u : ℝ) ^ n := pow_pos hu' n
        simp only [sgn, hpos, ↓reduceIte, one_mul, abs_of_pos hu']
    rw [hdet_u, hscl_u, Matrix.smul_apply, smul_eq_mul, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  let ψ : PGL(n, ℝ) →* SL(n, ℝ) := Matrix.ProjGenLinGroup.lift φ hφ_scalar
  have hdet_cont : Continuous (fun A : GL (Fin n) ℝ ↦ A.det.val) :=
    (continuous_det_matrix n).comp Units.continuous_val
  have hsgn_cont : Continuous (fun A : GL (Fin n) ℝ ↦ sgn A.det.val) := by
    refine continuous_if ?_ continuous_const.continuousOn continuous_const.continuousOn
    intro A hA
    exfalso
    have hcl : IsClosed {A : GL (Fin n) ℝ | 0 < A.det.val} := by
      have heq : {A : GL (Fin n) ℝ | 0 < A.det.val} = {A : GL (Fin n) ℝ | 0 ≤ A.det.val} := by
        ext B
        change 0 < B.det.val ↔ 0 ≤ B.det.val
        exact ⟨le_of_lt, fun h ↦ lt_of_le_of_ne h (Ne.symm B.det.ne_zero)⟩
      rw [heq]; exact isClosed_le continuous_const hdet_cont
    have hop : IsOpen {A : GL (Fin n) ℝ | 0 < A.det.val} := isOpen_lt continuous_const hdet_cont
    rw [hcl.frontier_eq, hop.interior_eq, Set.sdiff_self] at hA
    exact hA
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    have hscl_cont : Continuous (fun A : GL (Fin n) ℝ ↦ scl A.det.val) :=
      hsgn_cont.mul ((hdet_cont.abs).rpow_const fun A ↦ Or.inl (abs_pos.mpr A.det.ne_zero).ne')
    exact continuous_matrix fun i j ↦ hscl_cont.mul (Units.continuous_val.matrix_elem i j)
  have hψ_cont : Continuous ψ :=
    (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center (GL (Fin n) ℝ))).isQuotientMap
      |>.continuous_iff.mpr hφ_cont
  have hleft : LeftInverse ψ Matrix.SpecialLinearGroup.toPGL := fun g ↦ by
    apply Subtype.ext
    change scl (Matrix.SpecialLinearGroup.toGL g).det.val • g.val = g.val
    simp [scl, sgn]
  have hright : RightInverse ψ Matrix.SpecialLinearGroup.toPGL := fun x ↦ by
    induction x using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    change Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL (φ A)) =
      Matrix.ProjGenLinGroup.mk A
    rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    have hscl_ne : scl A.det.val ≠ 0 := by
      intro h0
      have h1 := hscl_pow A.det.ne_zero
      rw [h0, zero_pow (by omega), zero_mul] at h1
      exact zero_ne_one h1
    refine ⟨(Units.mk0 (scl A.det.val) hscl_ne)⁻¹, Units.ext ?_⟩
    ext i j
    change ((scl A.det.val • A.val) *
      (Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 (scl A.det.val) hscl_ne)⁻¹).val) i j =
      A.val i j
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Units.val_inv_eq_inv_val,
      Units.val_mk0, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      mul_comm (scl A.det.val), mul_assoc, mul_inv_cancel₀ hscl_ne, mul_one]
  let e : SL(n, ℝ) ≃ₜ* PGL(n, ℝ) :=
    { toFun := Matrix.SpecialLinearGroup.toPGL
      invFun := ψ
      left_inv := hleft
      right_inv := hright
      map_mul' := map_mul _
      continuous_toFun := continuous_specialLinearGroup_toPGL
      continuous_invFun := hψ_cont }
  have himg_int : ∀ x : PGL(n, ℝ),
      x ∈ pglIntSubgroup n ↔ e.symm x ∈ specialLinearIntSubgroup n := fun x ↦ by
    constructor
    · rintro ⟨q, rfl⟩
      induction q using Matrix.ProjGenLinGroup.induction_on with | mk γ =>
      have hdet_unit : γ.det = 1 ∨ γ.det = -1 := Int.units_eq_one_or γ.det
      rcases hdet_unit with h1 | hm1
      · let γSL : SL(n, ℤ) := ⟨γ.val, by
          simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val h1⟩
        have heq : Matrix.ProjGenLinGroup.map (Int.castRingHom ℝ) (Matrix.ProjGenLinGroup.mk γ) =
            e (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γSL) := by
          rw [Matrix.ProjGenLinGroup.map_mk]
          apply congrArg Matrix.ProjGenLinGroup.mk
          exact Units.ext (by ext i j; rfl)
        rw [heq, e.symm_apply_apply]
        exact (mem_specialLinearIntSubgroup_iff _).mpr ⟨γSL, rfl⟩
      · let γSL : SL(n, ℤ) := ⟨-γ.val, by
          rw [Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow]
          have hdet_m1 : γ.val.det = -1 := by
            simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val hm1
          rw [hdet_m1]; norm_num⟩
        have heq : Matrix.ProjGenLinGroup.map (Int.castRingHom ℝ) (Matrix.ProjGenLinGroup.mk γ) =
            e (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γSL) := by
          rw [Matrix.ProjGenLinGroup.map_mk]
          change Matrix.ProjGenLinGroup.mk _ = Matrix.ProjGenLinGroup.mk _
          rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
          refine ⟨-1, Units.ext ?_⟩
          ext i j
          simp only [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
            Units.val_neg, Units.val_one, Matrix.mul_diagonal, mul_neg, mul_one]
          change -((γ.val i j : ℤ) : ℝ) = ((-γ.val i j : ℤ) : ℝ)
          simp
        rw [heq, e.symm_apply_apply]
        exact (mem_specialLinearIntSubgroup_iff _).mpr ⟨γSL, rfl⟩
    · intro hx
      rcases (mem_specialLinearIntSubgroup_iff _).mp hx with ⟨γSL, hγSL⟩
      have hx' : x = e (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γSL) := by
        rw [hγSL, e.apply_symm_apply]
      rw [hx']
      refine ⟨Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL γSL), ?_⟩
      rw [Matrix.ProjGenLinGroup.map_mk]
      apply congrArg Matrix.ProjGenLinGroup.mk
      exact Units.ext (by ext i j; rfl)
  have hdisc_pgl : DiscreteTopology (pglIntSubgroup n) := by
    have : DiscreteTopology (specialLinearIntSubgroup n) :=
      discreteTopology_specialLinearIntSubgroup n
    let f : pglIntSubgroup n → specialLinearIntSubgroup n :=
      fun γ ↦ ⟨e.symm γ.val, (himg_int γ.val).mp γ.property⟩
    have hf_cont : Continuous f :=
      Continuous.subtype_mk (e.symm.continuous.comp continuous_subtypeVal) _
    have hf_inj : Injective f := fun a b h ↦
      Subtype.ext (e.symm.injective (congrArg Subtype.val h))
    exact DiscreteTopology.of_continuous_injective hf_cont hf_inj
  have : Countable (pglIntSubgroup n) := countable_pglIntSubgroup n
  let μPGL : Measure PGL(n, ℝ) := μSL.map e
  have : μPGL.IsHaarMeasure := e.isHaarMeasure_map μSL
  have : μPGL.Regular := Measure.Regular.map e.toHomeomorph
  let Spgl : Set PGL(n, ℝ) := e '' siegelLeftSet n
  have hSpgl_open : IsOpen Spgl := e.toHomeomorph.isOpenMap _ (isOpen_siegelLeftSet n)
  have hSpgl_ne : μPGL Spgl ≠ ⊤ := by
    have he_meas : Measurable (fun g : SL(n, ℝ) ↦ e g) := e.continuous.measurable
    change (μSL.map (fun g : SL(n, ℝ) ↦ e g)) Spgl ≠ ⊤
    rw [Measure.map_apply he_meas hSpgl_open.measurableSet,
      Set.preimage_image_eq _ e.injective]
    exact hS_ne_top
  have hSpgl_cov : ∀ x : PGL(n, ℝ), ∃ γ ∈ pglIntSubgroup n, γ * x ∈ Spgl := fun x ↦ by
    obtain ⟨γ, hγ, hγx⟩ := exists_slInt_mul_mem_siegelLeftSet hn (e.symm x)
    refine ⟨e γ, (himg_int (e γ)).mpr (by simpa using hγ), ?_⟩
    rw [show e γ * x = e (γ * e.symm x) from by rw [map_mul, e.apply_symm_apply]]
    exact ⟨γ * e.symm x, hγx, rfl⟩
  exact ⟨μPGL, inferInstance, inferInstance,
    isMeasureLattice_of_exists_finite_cover hSpgl_open.measurableSet hSpgl_ne hSpgl_cov⟩

private lemma borelHarishChandra_pglIntLattice_even {n : ℕ} (hn : 1 ≤ n) (heven : Even n)
    [MeasurableSpace PGL(n, ℝ)] [BorelSpace PGL(n, ℝ)]
    {μSL : Measure SL(n, ℝ)} [μSL.IsHaarMeasure]
    (hS_ne_top : μSL (siegelLeftSet n) ≠ ⊤) :
    ∃ (μ : Measure PGL(n, ℝ)),
      μ.IsHaarMeasure ∧ μ.Regular ∧ (pglIntSubgroup n).IsMeasureLattice μ := by
  have : LocallyCompactSpace SL(n, ℝ) := locallyCompactSpace_sl n
  have : Fact (Even (Fintype.card (Fin n))) := ⟨by simpa using heven⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let π : SL(n, ℝ) →* PGL(n, ℝ) := Matrix.SpecialLinearGroup.toPGL
  have hπ_cont : Continuous π := continuous_specialLinearGroup_toPGL
  let negI : SL(n, ℝ) := ⟨-1, by
    rw [Matrix.det_neg, Fintype.card_fin, heven.neg_one_pow, one_mul, Matrix.det_one]⟩
  have hnegI_sq : negI * negI = 1 := by
    apply Subtype.ext
    change (-1 : Matrix (Fin n) (Fin n) ℝ) * (-1) = 1
    simp
  have hπ_negI : π negI = 1 := by
    change Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL negI) = 1
    rw [show Matrix.SpecialLinearGroup.toGL negI = Matrix.GeneralLinearGroup.scalar (Fin n) (-1)
      from Units.ext (by
        ext i j
        change (-1 : Matrix (Fin n) (Fin n) ℝ) i j =
          (Matrix.GeneralLinearGroup.scalar (Fin n) (-1)).val i j
        simp only [Matrix.neg_apply, Matrix.one_apply, Matrix.GeneralLinearGroup.coe_scalar,
          Matrix.scalar_apply, Units.val_neg, Units.val_one, Matrix.diagonal_apply]
        by_cases hij : i = j <;> simp [hij])]
    exact Matrix.ProjGenLinGroup.mk_scalar (-1)
  have hπ_eq_iff : ∀ g h : SL(n, ℝ), π g = π h ↔ g = h ∨ g = negI * h := fun g h ↦ by
    constructor
    · intro hgh
      rcases Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hgh with ⟨u, hu⟩
      have hdet := congrArg (fun M : GL (Fin n) ℝ ↦ M.det.val) hu
      simp only [map_mul, Units.val_mul, Matrix.GeneralLinearGroup.val_det_apply,
        Matrix.SpecialLinearGroup.coe_GL_coe_matrix, g.property, h.property, one_mul,
        Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.det_diagonal,
        Finset.prod_const, Finset.card_fin] at hdet
      have habs : |(u : ℝ)| = 1 := by
        have hpow : |(u : ℝ)| ^ n = 1 := by
          rw [← abs_pow, hdet, abs_one]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (pow_lt_one₀ (abs_nonneg _) hlt (by omega)) hpow
        · exact ne_of_gt (one_lt_pow₀ hgt (by omega)) hpow
      rcases eq_or_eq_neg_of_abs_eq habs with hu1 | hum1
      · left
        apply Subtype.ext
        have hmat := congrArg Units.val hu
        simpa [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hu1] using hmat
      · right
        apply Subtype.ext
        have hmat := congrArg Units.val hu
        simp only [Units.val_mul, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
          Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, hum1] at hmat
        ext i j
        have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hmat
        simp only [Matrix.mul_diagonal, mul_neg, mul_one] at hij
        change g.val i j = ((-1 : Matrix (Fin n) (Fin n) ℝ) * h.val) i j
        rw [neg_mul, one_mul, Matrix.neg_apply, ← hij, neg_neg]
    · rintro (rfl | rfl)
      · rfl
      · rw [map_mul, hπ_negI, one_mul]
  let dInt : Fin n → ℤˣ := fun i ↦ if i.val = 0 then -1 else 1
  let dReal : Fin n → ℝˣ := fun i ↦ if i.val = 0 then -1 else 1
  let DZ : GL (Fin n) ℤ := glDiagHom n ℤ dInt
  let DR : GL (Fin n) ℝ := glDiagHom n ℝ dReal
  have hDR_sq : DR * DR = 1 := by
    apply Units.ext; ext i j
    simp only [DR, Units.val_mul, Units.val_one, coe_glDiagHom_apply,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, dReal]
      split_ifs <;> norm_num
    · simp [hij]
  have hDR_det : DR.det.val = -1 := by
    let i0 : Fin n := ⟨0, by omega⟩
    rw [Matrix.GeneralLinearGroup.val_det_apply, coe_glDiagHom_apply, Matrix.det_diagonal,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest : ∏ i ∈ Finset.univ.erase i0, (dReal i : ℝ) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hne : i.val ≠ 0 := fun h0 ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h0)
        simp [dReal, hne]
    rw [hrest, mul_one]
    simp [dReal, i0]
  let j : PGL(n, ℝ) := Matrix.ProjGenLinGroup.mk DR
  have hj_sq : j * j = 1 := by
    rw [← map_mul, hDR_sq, map_one]
  have hj_mem : j ∈ pglIntSubgroup n := by
    refine ⟨Matrix.ProjGenLinGroup.mk DZ, ?_⟩
    rw [Matrix.ProjGenLinGroup.map_mk]
    apply congrArg Matrix.ProjGenLinGroup.mk
    apply Units.ext; ext i j'
    change ((DZ.val i j' : ℤ) : ℝ) = DR.val i j'
    simp only [DZ, DR, coe_glDiagHom_apply, Matrix.diagonal_apply]
    by_cases hij : i = j'
    · subst hij
      simp only [↓reduceIte, dInt, dReal]
      split_ifs <;> norm_num
    · simp [hij]
  have hsign_j : (Matrix.ProjGenLinGroup.signDet j : SignType) = SignType.neg := by
    rw [Matrix.ProjGenLinGroup.val_signDet_mk, hDR_det]
    exact sign_neg (by norm_num)
  have hsign_π : ∀ g : SL(n, ℝ),
      (Matrix.ProjGenLinGroup.signDet (π g) : SignType) = SignType.pos :=
    fun g ↦ by
      change (Matrix.ProjGenLinGroup.signDet
        (Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL g)) : SignType) = SignType.pos
      rw [Matrix.ProjGenLinGroup.val_signDet_mk]
      have hdet : (Matrix.SpecialLinearGroup.toGL g).det.val = 1 := g.property
      rw [hdet]; exact sign_pos zero_lt_one
  have hsign_jπ : ∀ g : SL(n, ℝ),
      (Matrix.ProjGenLinGroup.signDet (j * π g) : SignType) = SignType.neg := fun g ↦ by
    rw [map_mul, Units.val_mul, hsign_j, hsign_π g]
    rfl
  have hgl_pos_mem_range : ∀ A : GL (Fin n) ℝ, 0 < A.det.val →
      ∃ g : SL(n, ℝ), π g = Matrix.ProjGenLinGroup.mk A := fun A hA ↦ by
    let t : ℝ := A.det.val ^ (-(n : ℝ)⁻¹)
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hA _
    have ht_pow : t ^ n = A.det.val⁻¹ := by
      rw [← Real.rpow_natCast t n, ← Real.rpow_mul hA.le, neg_mul,
        inv_mul_cancel₀ hn_pos.ne', Real.rpow_neg_one]
    let g : SL(n, ℝ) := ⟨t • A.val, by
      rw [Matrix.det_smul, Fintype.card_fin, ht_pow]
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using inv_mul_cancel₀ hA.ne'⟩
    refine ⟨g, ?_⟩
    change Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL g) =
      Matrix.ProjGenLinGroup.mk A
    rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨(Units.mk0 t ht_pos.ne')⁻¹, Units.ext ?_⟩
    ext i k
    change ((t • A.val) *
      (Matrix.GeneralLinearGroup.scalar (Fin n) (Units.mk0 t ht_pos.ne')⁻¹).val) i k = A.val i k
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Units.val_inv_eq_inv_val,
      Units.val_mk0, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm t,
      mul_assoc, mul_inv_cancel₀ ht_pos.ne', mul_one]
  have hdecomp : ∀ x : PGL(n, ℝ),
      (∃ g : SL(n, ℝ), π g = x) ∨ (∃ g : SL(n, ℝ), j * π g = x) := by
    intro x
    induction x using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    rcases lt_or_gt_of_ne A.det.ne_zero with hneg | hpos
    · right
      have hDA_pos : 0 < (DR * A).det.val := by
        rw [map_mul, Units.val_mul, hDR_det]; linarith
      obtain ⟨g, hg⟩ := hgl_pos_mem_range (DR * A) hDA_pos
      refine ⟨g, ?_⟩
      rw [hg, map_mul, ← mul_assoc, hj_sq, one_mul]
    · left
      exact hgl_pos_mem_range A hpos
  have hπ_open : IsOpenMap π := by
    intro U hU
    have hmk_quot : IsQuotientMap (Matrix.ProjGenLinGroup.mk : GL (Fin n) ℝ → PGL(n, ℝ)) :=
      (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center (GL (Fin n) ℝ))).isQuotientMap
    rw [← hmk_quot.isOpen_preimage]
    let posGL : Set (GL (Fin n) ℝ) := {A | 0 < A.det.val}
    have hdet_cont : Continuous (fun A : GL (Fin n) ℝ ↦ A.det.val) :=
      (continuous_det_matrix n).comp Units.continuous_val
    have hposGL_open : IsOpen posGL := isOpen_lt continuous_const hdet_cont
    let q : posGL → SL(n, ℝ) := fun A ↦
      ⟨(A.val.det.val ^ (-(n : ℝ)⁻¹)) • A.val.val, by
        rw [Matrix.det_smul, Fintype.card_fin, ← Real.rpow_natCast _ n,
          ← Real.rpow_mul A.property.le, neg_mul, inv_mul_cancel₀ hn_pos.ne', Real.rpow_neg_one]
        simpa [Matrix.GeneralLinearGroup.val_det_apply] using inv_mul_cancel₀ A.property.ne'⟩
    have hq_cont : Continuous q := by
      refine Continuous.subtype_mk ?_ _
      have ht_cont : Continuous (fun A : posGL ↦ A.val.det.val ^ (-(n : ℝ)⁻¹)) :=
        (hdet_cont.comp continuous_subtypeVal).rpow_const fun A ↦ Or.inl A.property.ne'
      exact continuous_matrix fun i k ↦
        ht_cont.mul ((Units.continuous_val.comp continuous_subtypeVal).matrix_elem i k)
    have hπ_q : ∀ A : posGL, π (q A) = Matrix.ProjGenLinGroup.mk A.val := fun A ↦ by
      have ht_pos : 0 < A.val.det.val ^ (-(n : ℝ)⁻¹) := Real.rpow_pos_of_pos A.property _
      change Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL (q A)) =
        Matrix.ProjGenLinGroup.mk A.val
      rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]
      refine ⟨(Units.mk0 (A.val.det.val ^ (-(n : ℝ)⁻¹)) ht_pos.ne')⁻¹, Units.ext ?_⟩
      ext i k
      change (((A.val.det.val ^ (-(n : ℝ)⁻¹)) • A.val.val) *
        (Matrix.GeneralLinearGroup.scalar (Fin n)
          (Units.mk0 (A.val.det.val ^ (-(n : ℝ)⁻¹)) ht_pos.ne')⁻¹).val) i k = A.val.val i k
      rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Units.val_inv_eq_inv_val,
        Units.val_mk0, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul,
        mul_comm (A.val.det.val ^ (-(n : ℝ)⁻¹)), mul_assoc,
        mul_inv_cancel₀ ht_pos.ne', mul_one]
    have hpre_eq : (Matrix.ProjGenLinGroup.mk : GL (Fin n) ℝ → PGL(n, ℝ)) ⁻¹' (π '' U) =
        Subtype.val '' (q ⁻¹' (U ∪ (negI * ·) ⁻¹' U)) := by
      ext A
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_union]
      constructor
      · rintro ⟨g, hgU, hπg⟩
        have hA_pos : 0 < A.det.val := by
          rcases Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp hπg with ⟨u, hu⟩
          have hdet := congrArg (fun M : GL (Fin n) ℝ ↦ M.det.val) hu
          simp only [map_mul, Units.val_mul, Matrix.GeneralLinearGroup.val_det_apply,
            Matrix.SpecialLinearGroup.coe_GL_coe_matrix, g.property, one_mul,
            Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.det_diagonal,
            Finset.prod_const, Finset.card_fin] at hdet
          rw [Matrix.GeneralLinearGroup.val_det_apply, ← hdet]
          exact heven.pow_pos u.ne_zero
        refine ⟨⟨A, hA_pos⟩, ?_, rfl⟩
        have hπ_eq : π (q ⟨A, hA_pos⟩) = π g := by rw [hπ_q, hπg]
        rcases (hπ_eq_iff (q ⟨A, hA_pos⟩) g).mp hπ_eq with heq | heq
        · left; rwa [heq]
        · right
          show negI * q ⟨A, hA_pos⟩ ∈ U
          rwa [heq, ← mul_assoc, hnegI_sq, one_mul]
      · rintro ⟨⟨A, hA_pos⟩, hqU | hqU, rfl⟩
        · exact ⟨q ⟨A, hA_pos⟩, hqU, hπ_q ⟨A, hA_pos⟩⟩
        · exact ⟨negI * q ⟨A, hA_pos⟩, hqU, by rw [map_mul, hπ_negI, one_mul, hπ_q]⟩
    rw [hpre_eq]
    have hopen_sub : IsOpen (q ⁻¹' (U ∪ (negI * ·) ⁻¹' U)) :=
      (hU.union (hU.preimage (continuous_const_mul negI))).preimage hq_cont
    exact hposGL_open.isOpenEmbedding_subtypeVal.isOpenMap _ hopen_sub
  have hrange_closed : IsClosed (Set.range π) := by
    have hcompl : (Set.range π)ᶜ = (j * ·) '' Set.range π := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_image]
      constructor
      · intro hx
        rcases hdecomp x with ⟨g, rfl⟩ | ⟨g, rfl⟩
        · exact absurd ⟨g, rfl⟩ hx
        · exact ⟨π g, ⟨g, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩ ⟨h, hh⟩
        have hs := congrArg (fun z ↦ (Matrix.ProjGenLinGroup.signDet z : SignType)) hh
        rw [hsign_π h, hsign_jπ g] at hs
        exact absurd hs (by decide)
    rw [← isOpen_compl_iff, hcompl]
    exact (Homeomorph.mulLeft j).isOpenMap _ (by
      rw [← Set.image_univ]; exact hπ_open _ isOpen_univ)
  have hπ_proper : ∀ K : Set PGL(n, ℝ), IsCompact K → IsCompact (π ⁻¹' K) :=
    fun K hK ↦ by
    have hK'_comp : IsCompact (K ∩ Set.range π) := hK.inter_right hrange_closed
    have hcov_ball : ∀ g : SL(n, ℝ),
        ∃ C : Set SL(n, ℝ), IsCompact C ∧ g ∈ interior C := fun g ↦ by
      obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds g
      exact ⟨C, hC_comp, mem_interior_iff_mem_nhds.mpr hC_nhds⟩
    choose C hC_comp hC_int using hcov_ball
    have hcover : K ∩ Set.range π ⊆ ⋃ g : SL(n, ℝ), π '' interior (C g) := by
      rintro x ⟨_, ⟨g, rfl⟩⟩
      exact Set.mem_iUnion.mpr ⟨g, g, hC_int g, rfl⟩
    obtain ⟨F, hF⟩ := hK'_comp.elim_finite_subcover (fun g ↦ π '' interior (C g))
      (fun g ↦ hπ_open _ isOpen_interior) hcover
    have hsub : π ⁻¹' K ⊆ ⋃ g ∈ F, (C g ∪ (negI * ·) '' C g) := by
      intro x hx
      have hx' : π x ∈ K ∩ Set.range π := ⟨hx, x, rfl⟩
      have hxF := hF hx'
      simp only [Set.mem_iUnion, Set.mem_image] at hxF ⊢
      rcases hxF with ⟨g, hgF, y, hy_int, hy_eq⟩
      refine ⟨g, hgF, ?_⟩
      rcases (hπ_eq_iff x y).mp hy_eq.symm with rfl | rfl
      · left; exact interior_subset hy_int
      · right; exact ⟨y, interior_subset hy_int, rfl⟩
    have hunion_comp : IsCompact (⋃ g ∈ F, (C g ∪ (negI * ·) '' C g)) :=
      F.isCompact_biUnion fun g _ ↦
        (hC_comp g).union ((hC_comp g).image (continuous_const_mul negI))
    exact hunion_comp.of_isClosed_subset (hK.isClosed.preimage hπ_cont) hsub
  have hdisc_pgl : DiscreteTopology (pglIntSubgroup n) := by
    have : DiscreteTopology (specialLinearIntSubgroup n) :=
      discreteTopology_specialLinearIntSubgroup n
    have h1_open : IsOpen ({(1 : specialLinearIntSubgroup n)} : Set (specialLinearIntSubgroup n)) :=
      isOpen_discrete _
    rw [isOpen_induced_iff] at h1_open
    obtain ⟨V, hV_open, hV_eq⟩ := h1_open
    have h1V : (1 : SL(n, ℝ)) ∈ V := by
      have : (1 : specialLinearIntSubgroup n) ∈ Subtype.val ⁻¹' V := by rw [hV_eq]; rfl
      exact this
    have hneg_ne : negI ≠ 1 := by
      intro h
      have h00 := congrArg (fun g : SL(n, ℝ) ↦ g.val ⟨0, by omega⟩ ⟨0, by omega⟩) h
      simp [negI] at h00
      linarith
    let U : Set SL(n, ℝ) := V ∩ {negI}ᶜ
    have hU_open : IsOpen U := hV_open.inter isClosed_singleton.isOpen_compl
    have hW_open : IsOpen (π '' U) := hπ_open U hU_open
    have h1W : (1 : PGL(n, ℝ)) ∈ π '' U := ⟨1, ⟨h1V, hneg_ne.symm⟩, map_one π⟩
    have hW_inter : (Subtype.val : pglIntSubgroup n → PGL(n, ℝ)) ⁻¹' (π '' U) = {1} := by
      ext ⟨γ, hγ⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, huU, hπu⟩
        rcases hγ with ⟨q, hq⟩
        induction q using Matrix.ProjGenLinGroup.induction_on with | mk M =>
        have hdet_unit : M.det = 1 ∨ M.det = -1 := Int.units_eq_one_or M.det
        have hM_det_pos : M.det = 1 := by
          rcases hdet_unit with h1 | hm1
          · exact h1
          · exfalso
            have hsign := congrArg (fun z ↦ (Matrix.ProjGenLinGroup.signDet z : SignType))
              (hq.trans hπu.symm)
            rw [Matrix.ProjGenLinGroup.map_mk, Matrix.ProjGenLinGroup.val_signDet_mk,
              hsign_π u] at hsign
            have hdetR : (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) M).det.val = -1 := by
              have hdetM : M.val.det = -1 := by
                simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val hm1
              change ((Int.castRingHom ℝ).mapMatrix M.val).det = -1
              rw [← RingHom.map_det, hdetM, map_neg, map_one]
            rw [hdetR] at hsign
            exact absurd (sign_neg (by norm_num : (-1 : ℝ) < 0) ▸ hsign) (by decide)
        let MSL : SL(n, ℤ) := ⟨M.val, by
          simpa [Matrix.GeneralLinearGroup.val_det_apply] using congrArg Units.val hM_det_pos⟩
        let gM : SL(n, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) MSL
        have hgM_mem : gM ∈ specialLinearIntSubgroup n :=
          (mem_specialLinearIntSubgroup_iff _).mpr ⟨MSL, rfl⟩
        have hπ_gM : π gM = γ := by
          rw [← hq, Matrix.ProjGenLinGroup.map_mk]
          apply congrArg Matrix.ProjGenLinGroup.mk
          exact Units.ext (by ext i k; rfl)
        have hπ_eq : π u = π gM := hπu.trans hπ_gM.symm
        have hu_int : u ∈ specialLinearIntSubgroup n := by
          rcases (hπ_eq_iff u gM).mp hπ_eq with rfl | rfl
          · exact hgM_mem
          · have hneg_int : negI ∈ specialLinearIntSubgroup n := by
              let negZ : SL(n, ℤ) := ⟨-1, by
                rw [Matrix.det_neg, Fintype.card_fin, heven.neg_one_pow, one_mul, Matrix.det_one]⟩
              refine (mem_specialLinearIntSubgroup_iff _).mpr ⟨negZ, ?_⟩
              apply Subtype.ext; ext i k
              change (((-1 : Matrix (Fin n) (Fin n) ℤ) i k : ℤ) : ℝ) =
                (-1 : Matrix (Fin n) (Fin n) ℝ) i k
              simp [Matrix.one_apply]
            exact Subgroup.mul_mem _ hneg_int hgM_mem
        have hu1 : u = 1 := by
          have : (⟨u, hu_int⟩ : specialLinearIntSubgroup n) ∈ Subtype.val ⁻¹' V := huU.1
          rw [hV_eq] at this
          exact congrArg Subtype.val this
        exact Subtype.ext (show γ = 1 by rw [← hπu, hu1, map_one])
      · intro h1
        have hγ1 : γ = 1 := congrArg Subtype.val h1
        simpa [hγ1] using h1W
    rw [discreteTopology_iff_isOpen_singleton]
    intro γ
    have h1_open' : IsOpen ({(1 : pglIntSubgroup n)} : Set (pglIntSubgroup n)) := by
      rw [← hW_inter]
      exact hW_open.preimage continuous_subtypeVal
    have himg : (γ * ·) '' ({(1 : pglIntSubgroup n)} : Set (pglIntSubgroup n)) = {γ} := by
      simp
    rw [← himg]
    exact (Homeomorph.mulLeft γ).isOpenMap _ h1_open'
  have : Countable (pglIntSubgroup n) := countable_pglIntSubgroup n
  let μPGL : Measure PGL(n, ℝ) := μSL.map π + μSL.map (fun g ↦ j * π g)
  have hmap_j : Measure.map (j * ·) μPGL = μPGL := by
    have hj_meas : Measurable (fun x : PGL(n, ℝ) ↦ j * x) := (continuous_const_mul j).measurable
    have hπ_meas : Measurable π := hπ_cont.measurable
    have hjπ_meas : Measurable (fun g : SL(n, ℝ) ↦ j * π g) := hj_meas.comp hπ_meas
    rw [Measure.map_add _ _ hj_meas, Measure.map_map hj_meas hπ_meas,
      Measure.map_map hj_meas hjπ_meas]
    have hcomp : ((j * ·) ∘ fun g : SL(n, ℝ) ↦ j * π g) = π := by
      funext g; simp only [Function.comp_apply, ← mul_assoc, hj_sq, one_mul]
    rw [hcomp, add_comm]
    rfl
  have hmap_π : ∀ h : SL(n, ℝ), Measure.map (π h * ·) μPGL = μPGL := fun h ↦ by
    have hmul_meas : Measurable (fun x : PGL(n, ℝ) ↦ π h * x) :=
      (continuous_const_mul (π h)).measurable
    have hπ_meas : Measurable π := hπ_cont.measurable
    have hjπ_meas : Measurable (fun g : SL(n, ℝ) ↦ j * π g) :=
      (continuous_const_mul j).measurable.comp hπ_meas
    let h' : SL(n, ℝ) := ⟨DR.val * h.val * DR.val, by
      rw [Matrix.det_mul, Matrix.det_mul, h.property, mul_one]
      have hDR1 : DR.val.det = -1 := by
        simpa [Matrix.GeneralLinearGroup.val_det_apply] using hDR_det
      rw [hDR1]; norm_num⟩
    have hπ_h' : π h' = j * π h * j := by
      change Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL h') =
        Matrix.ProjGenLinGroup.mk DR *
          Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL h) *
          Matrix.ProjGenLinGroup.mk DR
      rw [← map_mul, ← map_mul]
      apply congrArg Matrix.ProjGenLinGroup.mk
      exact Units.ext rfl
    have hcomp1 : ((π h * ·) ∘ π) = π ∘ (h * ·) := by
      funext g; simp [map_mul]
    have hcomp2 : ((π h * ·) ∘ fun g : SL(n, ℝ) ↦ j * π g) =
        (fun g : SL(n, ℝ) ↦ j * π g) ∘ (h' * ·) := by
      funext g
      simp only [Function.comp_apply, map_mul, hπ_h', ← mul_assoc, hj_sq, one_mul]
    rw [Measure.map_add _ _ hmul_meas, Measure.map_map hmul_meas hπ_meas,
      Measure.map_map hmul_meas hjπ_meas, hcomp1, hcomp2,
      ← Measure.map_map hπ_meas (continuous_const_mul h).measurable,
      ← Measure.map_map hjπ_meas (continuous_const_mul h').measurable,
      map_mul_left_eq_self μSL h, map_mul_left_eq_self μSL h']
  have hμPGL_inv : μPGL.IsMulLeftInvariant := by
    refine ⟨fun x ↦ ?_⟩
    rcases hdecomp x with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact hmap_π h
    · have hcomp : ((j * π h) * ·) = (j * ·) ∘ (π h * ·) := by
        funext y; simp [mul_assoc]
      rw [hcomp, ← Measure.map_map (continuous_const_mul j).measurable
        (continuous_const_mul (π h)).measurable, hmap_π h, hmap_j]
  have hμPGL_fin : IsFiniteMeasureOnCompacts μPGL := by
    refine ⟨fun K hK ↦ ?_⟩
    have hπ_meas : Measurable π := hπ_cont.measurable
    have hjπ_meas : Measurable (fun g : SL(n, ℝ) ↦ j * π g) :=
      (continuous_const_mul j).measurable.comp hπ_meas
    rw [add_apply, Measure.map_apply hπ_meas hK.measurableSet,
      Measure.map_apply hjπ_meas hK.measurableSet]
    have h1 : μSL (π ⁻¹' K) < ⊤ := (hπ_proper K hK).measure_lt_top
    have hjK_comp : IsCompact ((j * ·) ⁻¹' K) := by
      have heq : (j * ·) ⁻¹' K = (j * ·) '' K := by
        ext y; simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hy ↦ ⟨j * y, hy, by rw [← mul_assoc, hj_sq, one_mul]⟩,
          fun ⟨z, hz, hy⟩ ↦ by rw [← hy, ← mul_assoc, hj_sq, one_mul]; exact hz⟩
      rw [heq]; exact hK.image (continuous_const_mul j)
    have h2 : μSL ((fun g ↦ j * π g) ⁻¹' K) < ⊤ := (hπ_proper _ hjK_comp).measure_lt_top
    exact ENNReal.add_lt_top.mpr ⟨h1, h2⟩
  have hμPGL_open : Measure.IsOpenPosMeasure μPGL := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    have hπ_meas : Measurable π := hπ_cont.measurable
    have hjπ_meas : Measurable (fun g : SL(n, ℝ) ↦ j * π g) :=
      (continuous_const_mul j).measurable.comp hπ_meas
    rw [add_apply, Measure.map_apply hπ_meas hU.measurableSet,
      Measure.map_apply hjπ_meas hU.measurableSet]
    obtain ⟨x, hxU⟩ := hUne
    rcases hdecomp x with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · have hpos : 0 < μSL (π ⁻¹' U) := (hU.preimage hπ_cont).measure_pos μSL ⟨g, hxU⟩
      exact (lt_of_lt_of_le hpos le_self_add).ne'
    · have hpos : 0 < μSL ((fun g ↦ j * π g) ⁻¹' U) :=
        (hU.preimage ((continuous_const_mul j).comp hπ_cont)).measure_pos μSL ⟨g, hxU⟩
      exact (lt_of_lt_of_le hpos le_add_self).ne'
  have : μPGL.IsHaarMeasure := ⟨⟩
  have : μPGL.Regular := by
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : PGL(n, ℝ))
    exact Measure.regular_of_isMulLeftInvariant hK_comp
      ⟨1, mem_interior_iff_mem_nhds.mpr hK_nhds⟩ hK_comp.measure_lt_top.ne
  let Spgl : Set PGL(n, ℝ) := π '' siegelLeftSet n
  have hSpgl_open : IsOpen Spgl := hπ_open _ (isOpen_siegelLeftSet n)
  have hSpgl_ne : μPGL Spgl ≠ ⊤ := by
    have hπ_meas : Measurable π := hπ_cont.measurable
    have hjπ_meas : Measurable (fun g : SL(n, ℝ) ↦ j * π g) :=
      (continuous_const_mul j).measurable.comp hπ_meas
    rw [add_apply, Measure.map_apply hπ_meas hSpgl_open.measurableSet,
      Measure.map_apply hjπ_meas hSpgl_open.measurableSet]
    have hpre1 : π ⁻¹' Spgl = siegelLeftSet n := by
      ext g
      simp only [Set.mem_preimage, Spgl, Set.mem_image]
      constructor
      · rintro ⟨h, hh, hgh⟩
        rcases (hπ_eq_iff g h).mp hgh.symm with rfl | rfl
        · exact hh
        · have hneg_eq : negI * h = ⟨-h.val, by
              rw [Matrix.det_neg, Fintype.card_fin, heven.neg_one_pow, one_mul, h.property]⟩ := by
            apply Subtype.ext
            change (-1 : Matrix (Fin n) (Fin n) ℝ) * h.val = -h.val
            simp
          rw [hneg_eq]
          exact (neg_mem_siegelLeftSet_iff heven h).mpr hh
      · intro hg; exact ⟨g, hg, rfl⟩
    have hpre2 : (fun g : SL(n, ℝ) ↦ j * π g) ⁻¹' Spgl = ∅ := by
      ext g
      simp only [Set.mem_preimage, Spgl, Set.mem_image, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      intro h _ hEq
      have hs := congrArg (fun z ↦ (Matrix.ProjGenLinGroup.signDet z : SignType)) hEq
      rw [hsign_π h, hsign_jπ g] at hs
      exact absurd hs (by decide)
    rw [hpre1, hpre2, measure_empty, add_zero]
    exact hS_ne_top
  have hSpgl_cov : ∀ x : PGL(n, ℝ), ∃ γ ∈ pglIntSubgroup n, γ * x ∈ Spgl := fun x ↦ by
    have hπ_int : ∀ γ ∈ specialLinearIntSubgroup n, π γ ∈ pglIntSubgroup n := by
      rintro γ hγ
      rcases (mem_specialLinearIntSubgroup_iff _).mp hγ with ⟨γSL, rfl⟩
      refine ⟨Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL γSL), ?_⟩
      rw [Matrix.ProjGenLinGroup.map_mk]
      apply congrArg Matrix.ProjGenLinGroup.mk
      exact Units.ext (by ext i k; rfl)
    rcases hdecomp x with ⟨g, rfl⟩ | ⟨g, rfl⟩
    · obtain ⟨γ, hγ, hγg⟩ := exists_slInt_mul_mem_siegelLeftSet hn g
      exact ⟨π γ, hπ_int γ hγ, γ * g, hγg, by rw [map_mul]⟩
    · obtain ⟨γ, hγ, hγg⟩ := exists_slInt_mul_mem_siegelLeftSet hn g
      refine ⟨π γ * j, Subgroup.mul_mem _ (hπ_int γ hγ) hj_mem, γ * g, hγg, ?_⟩
      rw [map_mul, mul_assoc, ← mul_assoc j j, hj_sq, one_mul]
  exact ⟨μPGL, inferInstance, inferInstance,
    isMeasureLattice_of_exists_finite_cover hSpgl_open.measurableSet hSpgl_ne hSpgl_cov⟩

private lemma borelHarishChandra_pglIntLattice_aux {n : ℕ} (hn : 1 ≤ n)
    [MeasurableSpace PGL(n, ℝ)] [BorelSpace PGL(n, ℝ)] :
    (∃ (μ : Measure PGL(n, ℝ)),
      μ.IsHaarMeasure ∧ μ.Regular ∧ (pglIntSubgroup n).IsMeasureLattice μ) ∧
    (∃ (μSL : Measure SL(n, ℝ)),
      μSL.IsHaarMeasure ∧ μSL.Regular ∧
        (specialLinearIntSubgroup n).IsMeasureLattice μSL) := by
  obtain ⟨μSL, hHaar, hReg, hS_ne_top, hLat⟩ := exists_haar_sl_siegel_ne_top hn
  rcases Nat.even_or_odd n with heven | hodd
  · exact ⟨borelHarishChandra_pglIntLattice_even hn heven hS_ne_top,
      ⟨μSL, hHaar, hReg, hLat⟩⟩
  · exact ⟨borelHarishChandra_pglIntLattice_odd hn hodd hS_ne_top,
      ⟨μSL, hHaar, hReg, hLat⟩⟩

end PrivateBorelHarishChandra

/-- Pure-proof under standard Lean axioms of the Borel–Harish-Chandra theorem for
$\mathrm{PGL}_n(\mathbb{Z}) \le \mathrm{PGL}_n(\mathbb{R})$ and
$\mathrm{SL}_n(\mathbb{Z}) \le \mathrm{SL}_n(\mathbb{R})$ ($n \ge 1$). -/
theorem borelHarishChandra_pglIntLattice_proof {n : ℕ} (hn : 1 ≤ n) :
    (∃ (μ : @Measure PGL(n, ℝ) (borel PGL(n, ℝ))),
      @Measure.IsHaarMeasure _ _ _ (borel _) μ ∧
      @Measure.Regular _ (borel _) _ μ ∧
      @Subgroup.IsMeasureLattice _ _ _ (borel _) (pglIntSubgroup n) μ) ∧
    (∃ (μSL : Measure SL(n, ℝ)),
      μSL.IsHaarMeasure ∧ μSL.Regular ∧ (specialLinearIntSubgroup n).IsMeasureLattice μSL) :=
  @borelHarishChandra_pglIntLattice_aux n hn (borel PGL(n, ℝ))
    (@BorelSpace.mk _ _ (borel PGL(n, ℝ)) rfl)

end Dynamics
