module

public import PaperLib.Combinatorics.BohrRank.CompactConvolution
public import PaperLib.Dynamics.NilfactorGowers.KroneckerFactor
public import Mathlib.Topology.Algebra.PontryaginDual

import PaperLib.MeasureTheory.Measure.VagueCompactness
import PaperLib.Topology.Algebra.Group.BohrTopology
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.Sequence
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Star

/-!
# Kronecker Factors and Three-Term Ergodic Averages for Countable Abelian Actions

Følner uniform Cesàro limits, unitary Mean Ergodic Theorem, Følner van der Corput inequality,
abelian Koopman eigenvalue and Kronecker subspaces, finite-index fixed-space character
decomposition, Hilbert–Schmidt weak-mixing criterion, and the finite-index three-term
characteristic-factor theorem for ergodic measure-preserving actions of countable discrete additive
abelian groups `G` on probability spaces `(X, μ)`.

## Main declarations

- `MeasureTheory.IsAddFolnerSeq`, `MeasureTheory.exists_isAddFolnerSeq`,
  `MeasureTheory.HasAddUCLim`, `MeasureTheory.hasAddUCLim_unitary_starProjection`,
  `MeasureTheory.vanDerCorput_folner`.
- `MeasureTheory.koopmanOp`, `MeasureTheory.koopmanOp_star`,
  `MeasureTheory.ae_eq_const_of_forall_comp_ae_eq`,
  `MeasureTheory.abelianFixedSubspace`, `MeasureTheory.hasAddUCLim_koopman_hom`,
  `MeasureTheory.ae_norm_eq_norm_of_koopman_eigenvector`,
  `MeasureTheory.exists_smul_of_koopman_eigenvector`,
  `MeasureTheory.inner_eq_zero_of_koopman_eigenvector_ne`.
- `MeasureTheory.abelianEigenvalueSubgroup`, `MeasureTheory.abelianEigenvalueSubgroup_def`,
  `MeasureTheory.countable_abelianEigenvalueSubgroup`,
  `MeasureTheory.abelianKroneckerSubspace`, `MeasureTheory.abelianKroneckerProj`,
  `MeasureTheory.fixedSubspace_le_abelianKroneckerSubspace_of_finiteIndex`,
  `MeasureTheory.exists_orthonormalBasis_abelianFixedSubspace_of_finiteIndex`,
  `MeasureTheory.hasAddUCLim_norm_inner_sq_zero_of_mem_orthogonal`.
- `MeasureTheory.hasAddUCLim_threeTerm_zero_of_mem_orthogonal`,
  `MeasureTheory.hasAddUCLim_threeTerm_eq_kroneckerProj`.

## References

* John T. Griesmer, Anh N. Le, Thái Hoàng Lê, *Bohr sets in sumsets II: countable abelian
  groups*, arXiv:2207.04150 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Function Set TopologicalAddGroup TopologicalSpace
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Pointwise symmDiff Topology

namespace MeasureTheory

/-! ### 1. Additive Følner sequences, `HasAddUCLim`, Mean Ergodic Theorem, and Van der Corput -/

private def DiscreteAddCopy (G : Type*) : Type _ := G
private instance {G : Type*} [AddCommGroup G] : AddCommGroup (DiscreteAddCopy G) :=
  inferInstanceAs (AddCommGroup G)
private instance {G : Type*} [Countable G] : Countable (DiscreteAddCopy G) :=
  inferInstanceAs (Countable G)
private instance {G : Type*} : TopologicalSpace (DiscreteAddCopy G) := ⊥
private instance {G : Type*} : DiscreteTopology (DiscreteAddCopy G) := ⟨rfl⟩
private instance {G : Type*} [AddCommGroup G] : ContinuousAdd (DiscreteAddCopy G) :=
  ⟨continuous_of_discreteTopology⟩
private instance {G : Type*} [AddCommGroup G] : ContinuousNeg (DiscreteAddCopy G) :=
  ⟨continuous_of_discreteTopology⟩
private instance {G : Type*} [AddCommGroup G] : IsTopologicalAddGroup (DiscreteAddCopy G) := {}

private lemma tendsto_finset_sum' {ι α M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma inv_card_smul_sum_const {G E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset G} (hs : s.Nonempty) (c : E) : ((s.card : ℝ)⁻¹) • ∑ _x ∈ s, c = c := by
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hs.card_pos.ne'), one_smul]

private lemma norm_inv_card_smul_sum_sub_le {G E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : G → E} {C : ℝ} (huv : ∀ g, ‖u g - v g‖ ≤ C) {s : Finset G} (hs : s.Nonempty) :
    ‖((s.card : ℝ)⁻¹) • ∑ g ∈ s, u g - ((s.card : ℝ)⁻¹) • ∑ g ∈ s, v g‖ ≤ C := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun g _ ↦ huv g)) (inv_nonneg.mpr hpos.le)).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul])

section AddFolner
variable {G : Type*} [AddCommGroup G]
private def addTranslateFinset (g : G) (s : Finset G) : Finset G :=
  s.map ⟨(g + ·), add_right_injective g⟩
private lemma mem_addTranslateFinset {g x : G} {s : Finset G} :
    x ∈ addTranslateFinset g s ↔ -g + x ∈ s := by
  simp only [addTranslateFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h ↦ ⟨-g + x, h, by abel⟩⟩
/-- A sequence `F : ℕ → Finset G` is an **additive Følner sequence** if every `F N` is nonempty
and `|(g +ᵥ F N) ∆ F N| / |F N| → 0` for every `g : G`. -/
def IsAddFolnerSeq (F : ℕ → Finset G) : Prop :=
  (∀ N, (F N).Nonempty) ∧ ∀ g : G,
    Tendsto (fun N ↦ (Nat.card ↥((g +ᵥ (F N : Set G)) ∆ (F N : Set G)) : ℝ) / ((F N).card : ℝ))
      atTop (𝓝 0)
/-- Definitional unfolding of `MeasureTheory.IsAddFolnerSeq`. -/
lemma isAddFolnerSeq_def (F : ℕ → Finset G) :
    IsAddFolnerSeq F = ((∀ N, (F N).Nonempty) ∧ ∀ g : G,
      Tendsto (fun N ↦ (Nat.card ↥((g +ᵥ (F N : Set G)) ∆ (F N : Set G)) : ℝ) / ((F N).card : ℝ))
        atTop (𝓝 0)) := by rfl
@[grind =] lemma isAddFolnerSeq_iff (F : ℕ → Finset G) :
    IsAddFolnerSeq F ↔ (∀ N, (F N).Nonempty) ∧ ∀ g : G,
      Tendsto (fun N ↦ (Nat.card ↥((g +ᵥ (F N : Set G)) ∆ (F N : Set G)) : ℝ) / ((F N).card : ℝ))
        atTop (𝓝 0) := by rfl
/-- Every stage of an additive Følner sequence is nonempty. -/
lemma IsAddFolnerSeq.nonempty {F : ℕ → Finset G} (hF : IsAddFolnerSeq F) (N : ℕ) :
    (F N).Nonempty := hF.1 N
/-- Every stage of an additive Følner sequence has positive cardinality. -/
lemma IsAddFolnerSeq.card_pos {F : ℕ → Finset G} (hF : IsAddFolnerSeq F) (N : ℕ) :
    0 < (F N).card := (hF.nonempty N).card_pos
private lemma natCard_vadd_symmDiff_eq_card [DecidableEq G] (g : G) (s : Finset G) :
    Nat.card ↥((g +ᵥ (s : Set G)) ∆ (s : Set G)) = ((addTranslateFinset g s) ∆ s).card := by
  have hcoe : (addTranslateFinset g s : Set G) = g +ᵥ (s : Set G) := by
    ext x; simp [mem_addTranslateFinset, mem_vadd_set_iff_neg_vadd_mem]
  rw [← hcoe, ← Finset.coe_symmDiff, Nat.card_coe_set_eq, Set.ncard_coe_finset]
/-- Cardinality characterization of `IsAddFolnerSeq` using `Finset.image (g + ·)`. -/
theorem isAddFolnerSeq_iff_card_image_symmDiff [DecidableEq G] (F : ℕ → Finset G) :
    IsAddFolnerSeq F ↔ (∀ N, (F N).Nonempty) ∧ ∀ g : G,
      Tendsto (fun N ↦ ((((F N).image (g + ·)) ∆ F N).card : ℝ) / ((F N).card : ℝ))
        atTop (𝓝 0) := by
  simp only [isAddFolnerSeq_iff, natCard_vadd_symmDiff_eq_card, addTranslateFinset,
    Finset.map_eq_image, Function.Embedding.coeFn_mk]
/-- Translating each stage of an additive Følner sequence preserves `IsAddFolnerSeq`. -/
theorem IsAddFolnerSeq.translate {F : ℕ → Finset G} (hF : IsAddFolnerSeq F) (t : ℕ → G) :
    IsAddFolnerSeq (fun N ↦ (F N).map ⟨(t N + ·), add_right_injective (t N)⟩) := by
  refine ⟨fun N ↦ (hF.nonempty N).map, fun g ↦ (hF.2 g).congr fun N ↦ ?_⟩
  classical
  have hmap : addTranslateFinset g (addTranslateFinset (t N) (F N)) ∆
      addTranslateFinset (t N) (F N) =
      addTranslateFinset (t N) (addTranslateFinset g (F N) ∆ F N) := by
    ext x; simp only [Finset.mem_symmDiff, mem_addTranslateFinset]
    rw [show -g + (-t N + x) = -t N + (-g + x) by abel]
  change (Nat.card ↥((g +ᵥ (F N : Set G)) ∆ (F N : Set G)) : ℝ) / ((F N).card : ℝ) =
    (Nat.card ↥((g +ᵥ (addTranslateFinset (t N) (F N) : Set G)) ∆
      (addTranslateFinset (t N) (F N) : Set G)) : ℝ) / ((addTranslateFinset (t N) (F N)).card : ℝ)
  rw [natCard_vadd_symmDiff_eq_card, natCard_vadd_symmDiff_eq_card, hmap]
  simp only [addTranslateFinset, Finset.card_map]
/-- Extracting a subsequence along `φ → ∞` preserves `IsAddFolnerSeq`. -/
theorem IsAddFolnerSeq.subseq {F : ℕ → Finset G} (hF : IsAddFolnerSeq F) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : IsAddFolnerSeq (F ∘ φ) :=
  ⟨fun N ↦ hF.1 (φ N), fun g ↦ (hF.2 g).comp hφ⟩
private theorem exists_isAddFolnerSeq_discrete (H : Type*) [AddCommGroup H] [TopologicalSpace H]
    [DiscreteTopology H] [IsTopologicalAddGroup H] [Countable H] :
    ∃ F : ℕ → Finset H, IsAddFolnerSeq F := by
  classical
  have : Countable (Multiplicative H) := Multiplicative.ofAdd.surjective.countable
  obtain ⟨Fm, hne, hFm⟩ := TauCeti.hasFoelnerSets_iff_exists_seq.mp
    (TauCeti.Amenable.hasFoelnerSets (G := Multiplicative H))
  let toH : Multiplicative H ↪ H := ⟨Multiplicative.toAdd, Multiplicative.toAdd.injective⟩
  have hmem (s : Finset (Multiplicative H)) (x : H) : x ∈ s.map toH ↔ Multiplicative.ofAdd x ∈ s :=
    ⟨by rintro hx; rcases Finset.mem_map.mp hx with ⟨_, hy, rfl⟩; exact hy,
      fun hx ↦ Finset.mem_map.mpr ⟨Multiplicative.ofAdd x, hx, rfl⟩⟩
  refine ⟨fun N ↦ (Fm N).map toH, (isAddFolnerSeq_iff _).mpr ⟨fun N ↦ (hne N).map, fun g ↦ ?_⟩⟩
  let gm : Multiplicative H := Multiplicative.ofAdd g
  have hmap (N : ℕ) : addTranslateFinset g ((Fm N).map toH) ∆ ((Fm N).map toH) =
      ((gm • Fm N) ∆ Fm N).map toH := by
    ext x; simp only [Finset.mem_symmDiff, mem_addTranslateFinset, hmem, ofAdd_add, ofAdd_neg,
      Finset.mem_smul_finset]
    exact or_congr (and_congr_left fun _ ↦ ⟨fun h ↦ ⟨_, h, mul_inv_cancel_left _ _⟩,
      by rintro ⟨y, hy, hxy⟩; rw [← hxy, smul_eq_mul, inv_mul_cancel_left]; exact hy⟩)
      (and_congr_right fun _ ↦ not_congr ⟨fun h ↦ ⟨_, h, mul_inv_cancel_left _ _⟩,
        by rintro ⟨y, hy, hxy⟩; rw [← hxy, smul_eq_mul, inv_mul_cancel_left]; exact hy⟩)
  simpa only [natCard_vadd_symmDiff_eq_card, hmap, Finset.card_map] using hFm gm
end AddFolner

/-- Every countable additive abelian group admits an additive Følner sequence. -/
theorem exists_isAddFolnerSeq (G : Type*) [AddCommGroup G] [Countable G] :
    ∃ F : ℕ → Finset G, IsAddFolnerSeq F := exists_isAddFolnerSeq_discrete (DiscreteAddCopy G)

section AddUCLim
variable {G E : Type*} [AddCommGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- A map `u : G → E` has **additive uniform Cesàro limit** `L` if `|F N|⁻¹ • ∑ g ∈ F N, u g → L`
along every additive Følner sequence `F` on `G`. -/
def HasAddUCLim (u : G → E) (L : E) : Prop :=
  ∀ F : ℕ → Finset G, IsAddFolnerSeq F →
    Tendsto (fun N ↦ ((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, u g) atTop (𝓝 L)
/-- Definitional unfolding of `MeasureTheory.HasAddUCLim`. -/
lemma hasAddUCLim_def (u : G → E) (L : E) :
    HasAddUCLim u L = (∀ F : ℕ → Finset G, IsAddFolnerSeq F →
      Tendsto (fun N ↦ ((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, u g) atTop (𝓝 L)) := by rfl
@[grind =] lemma hasAddUCLim_iff (u : G → E) (L : E) :
    HasAddUCLim u L ↔ ∀ F : ℕ → Finset G, IsAddFolnerSeq F →
      Tendsto (fun N ↦ ((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, u g) atTop (𝓝 L) := by rfl
/-- Uniqueness of uniform Cesàro limits on countable additive abelian groups. -/
theorem HasAddUCLim.unique [Countable G] {u : G → E} {L₁ L₂ : E}
    (h₁ : HasAddUCLim u L₁) (h₂ : HasAddUCLim u L₂) : L₁ = L₂ :=
  let ⟨F, hF⟩ := exists_isAddFolnerSeq G; tendsto_nhds_unique (h₁ F hF) (h₂ F hF)
/-- Pointwise congruence for `MeasureTheory.HasAddUCLim`. -/
theorem HasAddUCLim.congr {u v : G → E} {L : E} (hu : HasAddUCLim u L) (h : ∀ g, u g = v g) :
    HasAddUCLim v L := fun F hF ↦ (hu F hF).congr fun N ↦ by simp only [h]
/-- Constant maps have uniform Cesàro limit equal to the constant. -/
theorem hasAddUCLim_const (c : E) : HasAddUCLim (fun _ : G ↦ c) c := fun F hF ↦ by
  simpa only [fun N ↦ inv_card_smul_sum_const (hF.1 N) c] using tendsto_const_nhds
/-- Uniform Cesàro limits are closed under addition. -/
theorem HasAddUCLim.add {u v : G → E} {L₁ L₂ : E} (hu : HasAddUCLim u L₁) (hv : HasAddUCLim v L₂) :
    HasAddUCLim (fun g ↦ u g + v g) (L₁ + L₂) := fun F hF ↦ by
  simpa only [Finset.sum_add_distrib, smul_add] using (hu F hF).add (hv F hF)
/-- Uniform Cesàro limits are closed under subtraction. -/
theorem HasAddUCLim.sub {u v : G → E} {L₁ L₂ : E} (hu : HasAddUCLim u L₁) (hv : HasAddUCLim v L₂) :
    HasAddUCLim (fun g ↦ u g - v g) (L₁ - L₂) := fun F hF ↦ by
  simpa only [Finset.sum_sub_distrib, smul_sub] using (hu F hF).sub (hv F hF)
/-- Uniform Cesàro limits commute with continuous `ℝ`-linear maps. -/
theorem HasAddUCLim.map_clm {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (A : E →L[ℝ] F') {u : G → E} {L : E} (hu : HasAddUCLim u L) :
    HasAddUCLim (fun g ↦ A (u g)) (A L) := fun F hF ↦
  ((A.continuous.tendsto L).comp (hu F hF)).congr fun N ↦ by
    simp only [Function.comp_apply, map_smul, map_sum]
/-- Uniform Cesàro limits are invariant under group translation `g ↦ u (t + g)`. -/
theorem HasAddUCLim.translate {u : G → E} {L : E} (hu : HasAddUCLim u L) (t : G) :
    HasAddUCLim (fun g ↦ u (t + g)) L := fun F hF ↦ by
  simpa [Finset.sum_map, Finset.card_map] using
    hu (fun N ↦ (F N).map ⟨(t + ·), add_right_injective t⟩) (hF.translate fun _ ↦ t)
/-- Uniform Cesàro limits converge uniformly over translates of any fixed Følner sequence. -/
theorem HasAddUCLim.tendsto_uniform_translate {u : G → E} {L : E} (hu : HasAddUCLim u L)
    {F₀ : ℕ → Finset G} (hF₀ : IsAddFolnerSeq F₀) :
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ t : G,
      ‖((F₀ N).card : ℝ)⁻¹ • (∑ x ∈ F₀ N, u (t + x)) - L‖ < ε := by
  intro ε hε; by_contra hnot
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := extraction_of_frequently_atTop
    (by simpa only [not_eventually, not_forall, not_lt] using hnot :
      ∃ᶠ N in atTop, ∃ t : G, ε ≤ ‖((F₀ N).card : ℝ)⁻¹ • (∑ x ∈ F₀ N, u (t + x)) - L‖)
  choose t ht using hφ_prop
  let F : ℕ → Finset G := fun k ↦ (F₀ (φ k)).map ⟨(t k + ·), add_right_injective (t k)⟩
  obtain ⟨k, hk⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp
    (hu F ((hF₀.subseq hφ_mono.tendsto_atTop).translate t))).eventually (gt_mem_nhds hε)).exists
  have htk : ε ≤ ‖((F k).card : ℝ)⁻¹ • (∑ g ∈ F k, u g) - L‖ := by
    simpa [F, Finset.sum_map, Finset.card_map] using ht k
  linarith
/-- Nonnegative squeeze lemma for `HasAddUCLim · 0`. -/
theorem hasAddUCLim_zero_of_norm_le {u : G → E} {a : G → ℝ}
    (hle : ∀ g, ‖u g‖ ≤ a g) (ha : HasAddUCLim a 0) : HasAddUCLim u 0 := fun F hF ↦ by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (ha F hF))
  have hpos : (0 : ℝ) < (F N).card := Nat.cast_pos.mpr (hF.card_pos N)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦ hle g)) (inv_nonneg.mpr hpos.le)
/-- Cauchy–Schwarz decay: if `0 ≤ a g` and `HasAddUCLim (fun g ↦ a g ^ 2) 0`, then
`HasAddUCLim a 0`. -/
theorem hasAddUCLim_zero_of_sq {a : G → ℝ} (ha : ∀ g, 0 ≤ a g)
    (hsq : HasAddUCLim (fun g ↦ a g ^ 2) 0) : HasAddUCLim a 0 := fun F hF ↦ by
  refine squeeze_zero (fun N ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun g _ ↦ ha g))
    (fun N ↦ ?_) (by simpa using (Real.continuous_sqrt.tendsto 0).comp (hsq F hF))
  have hpos : (0 : ℝ) < (F N).card := Nat.cast_pos.mpr (hF.card_pos N)
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (F N) a (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  dsimp only; rw [smul_eq_mul, mul_pow, inv_pow]
  exact (mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg _))).trans_eq
    (by field_simp [hpos.ne'])
/-- Shift-invariance of Følner averages for bounded sequences in a real normed space. -/
theorem tendsto_folner_shift_sub_zero {u : G → E} {B : ℝ} (hu : ∀ g, ‖u g‖ ≤ B)
    {F : ℕ → Finset G} (hF : IsAddFolnerSeq F) (h : G) :
    Tendsto (fun N ↦ ((F N).card : ℝ)⁻¹ • (∑ g ∈ F N, u (h + g) - ∑ g ∈ F N, u g))
      atTop (𝓝 0) := by
  classical
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa only [mul_zero] using ((isAddFolnerSeq_iff _).mp hF |>.2 h).const_mul B))
  have hpos : (0 : ℝ) < (F N).card := Nat.cast_pos.mpr (hF.card_pos N)
  rw [natCard_vadd_symmDiff_eq_card, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_eq_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  rw [show ∑ g ∈ F N, u (h + g) = ∑ y ∈ addTranslateFinset h (F N), u y by
      simp [addTranslateFinset], ← Finset.sum_sdiff_sub_sum_sdiff]
  have hs (s : Finset G) : ‖∑ y ∈ s, u y‖ ≤ B * (s.card : ℝ) :=
    (norm_sum_le s u).trans ((Finset.sum_le_sum fun y _ ↦ hu y).trans_eq (by simp [mul_comm]))
  exact (norm_sub_le _ _).trans ((add_le_add (hs _) (hs _)).trans_eq (by
    rw [← mul_add, ← Nat.cast_add, Finset.symmDiff_def,
      Finset.card_union_of_disjoint disjoint_sdiff_sdiff]))
end AddUCLim

section HilbertMETAndVdC
variable {G H : Type*} [AddCommGroup G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- **Abstract Hilbert-space Følner Mean Ergodic Theorem**: for a unitary representation
`U : G → (H →ₗᵢ[ℂ] H)`, `g ↦ U g v` has `HasAddUCLim` converging to `I.starProjection v`. -/
theorem hasAddUCLim_unitary_starProjection [CompleteSpace H] (U : G → H →ₗᵢ[ℂ] H)
    (hU_zero : ∀ v, U 0 v = v) (hU_add : ∀ g₁ g₂ v, U (g₁ + g₂) v = U g₁ (U g₂ v))
    (I : Submodule ℂ H) (hI_eq : ∀ w : H, w ∈ I ↔ ∀ g : G, U g w = w)
    [I.HasOrthogonalProjection] (v : H) :
    HasAddUCLim (fun g : G ↦ U g v) (I.starProjection v) := by
  have hU_adj (g : G) (x y : H) : ⟪U g x, y⟫_ℂ = ⟪x, U (-g) y⟫_ℂ := by
    conv_lhs => rw [← hU_zero y, ← add_neg_cancel g, hU_add]
    exact (U g).inner_map_map x (U (-g) y)
  let M : Submodule ℂ H := Submodule.span ℂ {x : H | ∃ (h : G) (w : H), x = U h w - w}
  have hM_orth : Mᗮ = I := by
    ext x; rw [hI_eq, Submodule.mem_orthogonal]
    refine ⟨fun hx g ↦ ext_inner_left ℂ fun w ↦ ?_, fun hx y hy ↦ ?_⟩
    · have h0 := hx (U (-g) w - w) (Submodule.subset_span ⟨-g, w, rfl⟩)
      rw [inner_sub_left, hU_adj, neg_neg, sub_eq_zero] at h0; exact h0
    · induction hy using Submodule.span_induction with
      | mem _ hy => rcases hy with ⟨h, w, rfl⟩; rw [inner_sub_left, hU_adj, hx (-h), sub_self]
      | zero => exact inner_zero_left x
      | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
      | smul _ _ _ ha => rw [inner_smul_left, ha, mul_zero]
  have havg_M (x : H) (hx : x ∈ M) : HasAddUCLim (fun g : G ↦ U g x) 0 := by
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨h, w, rfl⟩; intro F hF
      refine (tendsto_folner_shift_sub_zero (u := fun g ↦ U g w) (B := ‖w‖)
        (fun g ↦ by rw [(U g).norm_map]) hF h).congr fun N ↦ ?_
      congr 1; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ ↦ by
        dsimp only; symm; rw [map_sub, ← hU_add, add_comm g h]
    | zero => exact (hasAddUCLim_const (0 : H)).congr fun g ↦ (map_zero (U g)).symm
    | add a b _ _ ha hb =>
      simpa only [add_zero] using (ha.add hb).congr fun g ↦ (map_add (U g) a b).symm
    | smul c a _ ha =>
      intro F hF
      refine ((ha F hF).const_smul c).congr' (Eventually.of_forall fun N ↦ ?_) |>.trans (by simp)
      simp_rw [map_smul, ← Finset.smul_sum]; exact smul_comm _ _ _
  have havg_orth (y : H) (hy : y ∈ Iᗮ) : HasAddUCLim (fun g : G ↦ U g y) 0 := by
    rw [← hM_orth, Submodule.orthogonal_orthogonal_eq_closure] at hy
    intro F hF; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨x, hxM, hxy⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
    filter_upwards [(Metric.tendsto_nhds.mp (havg_M x hxM F hF)) (ε / 2) (half_pos hε)] with N hN
    rw [dist_zero_right] at hN ⊢
    have hsub := norm_inv_card_smul_sum_sub_le (u := fun g ↦ U g y) (v := fun g ↦ U g x)
      (fun g ↦ by rw [← map_sub, (U g).norm_map]) (hF.nonempty N)
    have hxy' : ‖y - x‖ < ε / 2 := by simpa [dist_eq_norm] using hxy
    have htri := norm_add_le (((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, U g y -
      ((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, U g x) (((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, U g x)
    rw [sub_add_cancel] at htri; linarith
  simpa only [add_zero] using (((hasAddUCLim_const _).congr fun g ↦
      ((hI_eq _).mp (I.starProjection_apply_mem v) g).symm).add
    (havg_orth _ (I.sub_starProjection_mem_orthogonal v))).congr fun g ↦ by
      rw [← map_add, add_sub_cancel]

private lemma norm_sq_inv_card_smul_sum_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (v : ι → H) :
    ‖((s.card : ℝ)⁻¹) • ∑ i ∈ s, v i‖ ^ 2 ≤ ((s.card : ℝ)⁻¹) * ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ ‖v i‖) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  calc ‖((s.card : ℝ)⁻¹) • ∑ i ∈ s, v i‖ ^ 2
      = (((s.card : ℝ)⁻¹) * ‖∑ i ∈ s, v i‖) ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    _ ≤ (((s.card : ℝ)⁻¹) * ∑ i ∈ s, ‖v i‖) ^ 2 := by gcongr; exact norm_sum_le _ _
    _ = ((s.card : ℝ) ^ 2)⁻¹ * (∑ i ∈ s, ‖v i‖) ^ 2 := by rw [mul_pow, inv_pow]
    _ ≤ ((s.card : ℝ) ^ 2)⁻¹ * ((∑ i ∈ s, ‖v i‖ ^ 2) * s.card) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr (sq_nonneg _))
    _ = ((s.card : ℝ)⁻¹) * ∑ i ∈ s, ‖v i‖ ^ 2 := by field_simp [hpos.ne']

/-- **Hilbert-space Følner Van der Corput inequality**. -/
theorem vanDerCorput_folner [Countable G] {u : G → H} {B : ℝ} (hu : ∀ g, ‖u g‖ ≤ B)
    {c : G → ℂ} (hc : ∀ h : G, HasAddUCLim (fun g ↦ ⟪u (g + h), u g⟫_ℂ) (c h))
    (hc_zero : HasAddUCLim (fun h ↦ ‖c h‖) 0) : HasAddUCLim u 0 := by
  obtain ⟨K, hK⟩ := exists_isAddFolnerSeq G
  intro F hF; refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := (hc_zero.tendsto_uniform_translate hK (ε ^ 2 / 4) (by positivity)).exists
  set S : Finset G := K M; have hS_ne : S.Nonempty := hK.nonempty M
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_ne.card_pos
  let wS : ℝ := ((S.card : ℝ) ^ 2)⁻¹
  have hS_bound : wS * ∑ s₁ ∈ S, ∑ s₂ ∈ S, ‖c (s₁ - s₂)‖ < ε ^ 2 / 4 := by
    have hinner (s₂ : G) : ((S.card : ℝ)⁻¹) * ∑ s₁ ∈ S, ‖c (s₁ - s₂)‖ < ε ^ 2 / 4 := by
      have h1 := hM (-s₂)
      rw [sub_zero, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hS_pos.le)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))] at h1
      simpa only [neg_add_eq_sub] using h1
    calc wS * ∑ s₁ ∈ S, ∑ s₂ ∈ S, ‖c (s₁ - s₂)‖
        = ((S.card : ℝ)⁻¹) * ∑ s₂ ∈ S, (((S.card : ℝ)⁻¹) * ∑ s₁ ∈ S, ‖c (s₁ - s₂)‖) := by
          dsimp only [wS]; rw [Finset.sum_comm, ← Finset.mul_sum, ← mul_assoc, sq, mul_inv]
      _ < ((S.card : ℝ)⁻¹) * ∑ _s₂ ∈ S, (ε ^ 2 / 4) :=
          mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty hS_ne fun s₂ _ ↦ hinner s₂)
            (inv_pos.mpr hS_pos)
      _ = ε ^ 2 / 4 := by simp [hS_pos.ne']
  have hshift : Tendsto (fun N ↦ ((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, u g -
      ((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, ((S.card : ℝ)⁻¹ • ∑ s ∈ S, u (g + s))) atTop (𝓝 0) := by
    have hsum : Tendsto (fun N ↦ -(((S.card : ℝ)⁻¹) • ∑ s ∈ S,
        ((F N).card : ℝ)⁻¹ • (∑ g ∈ F N, u (s + g) - ∑ g ∈ F N, u g))) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero, smul_zero, neg_zero] using
        ((tendsto_finset_sum' S fun s _ ↦ tendsto_folner_shift_sub_zero hu hF s).const_smul
          ((S.card : ℝ)⁻¹)).neg
    refine hsum.congr fun N ↦ ?_
    have heq : ((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, ((S.card : ℝ)⁻¹ • ∑ s ∈ S, u (g + s)) =
        ((S.card : ℝ)⁻¹) • ∑ s ∈ S, ((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, u (s + g) := by
      simp_rw [← Finset.smul_sum]
      rw [smul_comm (((F N).card : ℝ)⁻¹) (((S.card : ℝ)⁻¹)), Finset.sum_comm]
      exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun s _ ↦
        Finset.sum_congr rfl fun g _ ↦ congrArg u (add_comm g s)))
    rw [heq]; conv_rhs =>
      arg 1; rw [← inv_card_smul_sum_const hS_ne (((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, u g)]
    simp only [smul_sub, Finset.sum_sub_distrib, neg_sub]
  let wN : ℕ → ℝ := fun N ↦ ((F N).card : ℝ)⁻¹
  have hcorr (s₁ s₂ : G) : Tendsto (fun N ↦
      (wN N : ℂ) * ∑ g ∈ F N, ⟪u (g + s₁), u (g + s₂)⟫_ℂ) atTop (𝓝 (c (s₁ - s₂))) := by
    refine ((hc (s₁ - s₂)).translate s₂ F hF).congr fun N ↦ ?_
    change (wN N : ℂ) * _ = (wN N : ℂ) * _; congr 1
    exact Finset.sum_congr rfl fun g _ ↦ by
      dsimp only; rw [show s₂ + g + (s₁ - s₂) = g + s₁ by abel, add_comm s₂ g]
  have hsq_lim : Tendsto (fun N ↦
      wN N * ∑ g ∈ F N, ‖((S.card : ℝ)⁻¹) • ∑ s ∈ S, u (g + s)‖ ^ 2)
      atTop (𝓝 (((wS : ℂ) * ∑ s₁ ∈ S, ∑ s₂ ∈ S, c (s₁ - s₂)).re)) := by
    have hC := (tendsto_finset_sum' S fun s₁ _ ↦
      tendsto_finset_sum' S fun s₂ _ ↦ hcorr s₁ s₂).const_mul (wS : ℂ)
    refine ((Complex.continuous_re.tendsto _).comp hC).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    have hnorm_sq (g : G) : (‖((S.card : ℝ)⁻¹) • ∑ s ∈ S, u (g + s)‖ ^ 2 : ℝ) =
        ((wS : ℂ) * ∑ s₁ ∈ S, ∑ s₂ ∈ S, ⟪u (g + s₁), u (g + s₂)⟫_ℂ).re := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS_pos.le), mul_pow, inv_pow,
        Complex.re_ofReal_mul]; congr 1
      have hin : (‖∑ s ∈ S, u (g + s)‖ ^ 2 : ℝ) =
          (∑ s₁ ∈ S, ∑ s₂ ∈ S, ⟪u (g + s₁), u (g + s₂)⟫_ℂ).re := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; change (⟪_, _⟫_ℂ).re = _
        congr 1; rw [sum_inner]
        exact Finset.sum_congr rfl fun s₁ _ ↦ inner_sum _ _ _
      exact hin
    simp_rw [hnorm_sq]
    have hpush : wN N * ∑ g ∈ F N,
        ((wS : ℂ) * ∑ s₁ ∈ S, ∑ s₂ ∈ S, ⟪u (g + s₁), u (g + s₂)⟫_ℂ).re =
        ((wN N : ℂ) * ((wS : ℂ) *
          ∑ g ∈ F N, ∑ s₁ ∈ S, ∑ s₂ ∈ S, ⟪u (g + s₁), u (g + s₂)⟫_ℂ)).re := by
      rw [Complex.re_ofReal_mul]; congr 1; rw [Complex.re_ofReal_mul]
      simp_rw [Complex.re_ofReal_mul]; rw [← Finset.mul_sum]; congr 1
      exact (map_sum Complex.reAddGroupHom _ (F N)).symm
    rw [hpush]; congr 1; simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext s₁; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦
      Finset.sum_congr rfl fun g _ ↦ by ring
  have hre_lt : (((wS : ℂ) * ∑ s₁ ∈ S, ∑ s₂ ∈ S, c (s₁ - s₂)).re) < ε ^ 2 / 4 := by
    calc (((wS : ℂ) * ∑ s₁ ∈ S, ∑ s₂ ∈ S, c (s₁ - s₂)).re)
        ≤ ‖(wS : ℂ) * ∑ s₁ ∈ S, ∑ s₂ ∈ S, c (s₁ - s₂)‖ := Complex.re_le_norm _
      _ ≤ wS * ∑ s₁ ∈ S, ∑ s₂ ∈ S, ‖c (s₁ - s₂)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)) (by positivity)
      _ < ε ^ 2 / 4 := hS_bound
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hshift).eventually
      (gt_mem_nhds (half_pos hε)), hsq_lim.eventually (gt_mem_nhds hre_lt)] with N hN1 hN2
  rw [dist_zero_right]
  have hdbl_sq : ‖((F N).card : ℝ)⁻¹ • ∑ g ∈ F N,
      ((S.card : ℝ)⁻¹ • ∑ s ∈ S, u (g + s))‖ ^ 2 < ε ^ 2 / 4 :=
    (norm_sq_inv_card_smul_sum_le (F N) (hF.nonempty N) _).trans_lt hN2
  have hdbl_lt : ‖((F N).card : ℝ)⁻¹ • ∑ g ∈ F N,
      ((S.card : ℝ)⁻¹ • ∑ s ∈ S, u (g + s))‖ < ε / 2 := by
    nlinarith [norm_nonneg (((F N).card : ℝ)⁻¹ • ∑ g ∈ F N,
      ((S.card : ℝ)⁻¹ • ∑ s ∈ S, u (g + s)))]
  have htri := norm_add_le (((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, u g -
      ((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, ((S.card : ℝ)⁻¹ • ∑ s ∈ S, u (g + s)))
    (((F N).card : ℝ)⁻¹ • ∑ g ∈ F N, ((S.card : ℝ)⁻¹ • ∑ s ∈ S, u (g + s)))
  rw [sub_add_cancel] at htri; linarith
end HilbertMETAndVdC

/-! ### 2. Abelian Koopman spectrum, Kronecker subspace, finite-index & Hilbert–Schmidt -/

section AbelianKoopmanBasic
variable {G X : Type*} [MeasurableSpace X] {μ : Measure X}
/-- The Koopman linear isometry `U_g : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ` of `T : G → X → X`. -/
def koopmanOp (T : G → X → X) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) (g : G) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ (T g) (hT_mp g)
/-- Definitional unfolding of `MeasureTheory.koopmanOp`. -/
lemma koopmanOp_def (T : G → X → X) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) (g : G) :
    koopmanOp T hT_mp g = Lp.compMeasurePreservingₗᵢ ℂ (T g) (hT_mp g) := by rfl
/-- Almost-everywhere evaluation of `koopmanOp T hT_mp g v` as `v ∘ T g`. -/
lemma coeFn_koopmanOp (T : G → X → X) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (g : G) (v : Lp ℂ 2 μ) : (koopmanOp T hT_mp g v : X → ℂ) =ᵐ[μ] fun x ↦ v (T g x) := by
  rw [koopmanOp_def, Lp.compMeasurePreservingₗᵢ_apply]
  exact Lp.coeFn_compMeasurePreserving v (hT_mp g)
/-- Koopman operators commute with pointwise conjugation `star` on `Lp ℂ 2 μ`. -/
lemma koopmanOp_star {T : G → X → X} (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (g : G) (v : Lp ℂ 2 μ) : koopmanOp T hT_mp g (star v) = star (koopmanOp T hT_mp g v) := by
  apply Lp.ext
  filter_upwards [(coeFn_koopmanOp T hT_mp g (star v)).trans
      ((hT_mp g).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_star v)),
    (Lp.coeFn_star (koopmanOp T hT_mp g v)).trans
      ((coeFn_koopmanOp T hT_mp g v).mono fun _ hx ↦ congrArg star hx)] with x hx1 hx2
  rw [hx1, hx2]; rfl
private lemma koopmanOp_prod_prodMul [SigmaFinite μ] {T : G → X → X}
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) (g : G) (u v : Lp ℂ 2 μ) :
    Lp.compMeasurePreservingₗᵢ ℂ (Prod.map (T g) (T g)) ((hT_mp g).prod (hT_mp g))
        (Lp.prodMul u v) = Lp.prodMul (koopmanOp T hT_mp g u) (koopmanOp T hT_mp g v) := by
  apply Lp.ext; rw [Lp.compMeasurePreservingₗᵢ_apply]
  filter_upwards [(Lp.coeFn_compMeasurePreserving (Lp.prodMul u v) ((hT_mp g).prod (hT_mp g))).trans
      (((hT_mp g).prod (hT_mp g)).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul u v)),
    Lp.coeFn_prodMul (koopmanOp T hT_mp g u) (koopmanOp T hT_mp g v),
    Measure.quasiMeasurePreserving_fst.tendsto_ae (coeFn_koopmanOp T hT_mp g u),
    Measure.quasiMeasurePreserving_snd.tendsto_ae (coeFn_koopmanOp T hT_mp g v)] with
    z hz1 hz2 hzu hzv
  rw [hz1, hz2, hzu, hzv]; rfl
/-- **Ergodic invariant function lemma**: any a.e. strongly measurable function into a nonempty
metrizable space that is a.e. `T g`-invariant for every `g : G` is a.e. constant. -/
theorem ae_eq_const_of_forall_comp_ae_eq [IsProbabilityMeasure μ] {T : G → X → X}
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1)
    {Y : Type*} [TopologicalSpace Y] [MetrizableSpace Y] [Nonempty Y]
    {f : X → Y} (hf : AEStronglyMeasurable f μ) (hinv : ∀ g : G, f ∘ T g =ᵐ[μ] f) :
    ∃ c : Y, f =ᵐ[μ] Function.const X c := by
  borelize Y; rcases hf.isSeparable_ae_range with ⟨t, ht, hft⟩
  have _ := ht.secondCountableTopology
  let f₀ : X → Y := hf.mk f; have hf₀_m : Measurable f₀ := hf.stronglyMeasurable_mk.measurable
  have hf₀_ae : f =ᵐ[μ] f₀ := hf.ae_eq_mk
  refine exists_eventuallyEq_const_of_eventually_mem_of_forall_separating MeasurableSet hft
    fun U hU ↦ ?_
  have hinv₀ (g : G) : μ ((T g ⁻¹' (f₀ ⁻¹' U)) ∆ (f₀ ⁻¹' U)) = 0 := by
    have hsub : (T g ⁻¹' (f₀ ⁻¹' U)) ∆ (f₀ ⁻¹' U) ⊆ {x | f (T g x) ≠ f x} ∪
        {x | f x ≠ f₀ x} ∪ (T g ⁻¹' {x | f x ≠ f₀ x}) := by
      intro x hx; by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_not] at hnot
      rcases hnot with ⟨⟨h1, h2⟩, h3⟩
      have heq : f₀ (T g x) = f₀ x := by rw [← h3, h1, h2]
      rcases hx with ⟨hL, hR⟩ | ⟨hL, hR⟩ <;> exact hR (by simpa [heq] using hL)
    exact measure_mono_null hsub (measure_union_null (measure_union_null (ae_iff.mp (hinv g))
      (ae_iff.mp hf₀_ae)) ((hT_mp g).quasiMeasurePreserving.preimage_null (ae_iff.mp hf₀_ae)))
  rcases hT_erg (f₀ ⁻¹' U) (hf₀_m hU) hinv₀ with h0 | h1
  · right
    have hae : ∀ᵐ x ∂μ, f₀ x ∉ U := ae_iff.mpr (by simpa [Set.preimage] using h0)
    filter_upwards [hf₀_ae, hae] with x hx1 hx2; rwa [hx1]
  · left
    have hc0 : μ (f₀ ⁻¹' U)ᶜ = 0 := by
      rw [measure_compl (hf₀_m hU) (measure_ne_top μ _), measure_univ, h1, tsub_self]
    filter_upwards [hf₀_ae, ae_iff.mpr hc0] with x h1 h2; rwa [h1]
private lemma eLpNorm_top_mul_le [IsProbabilityMeasure μ] {f g : X → ℂ}
    (hf : MemLp f ⊤ μ) (hg : MemLp g ⊤ μ) :
    ‖((hf.mul hg).mono_exponent (p := 2) le_top).toLp (fun x ↦ f x * g x)‖ ≤
      (eLpNorm f ⊤ μ).toReal * (eLpNorm g ⊤ μ).toReal := by
  have hmul : MemLp (fun x ↦ f x * g x) ⊤ μ := hf.mul hg
  have hae : ∀ᵐ x ∂μ, ‖f x * g x‖ₑ ≤ eLpNorm f ⊤ μ * eLpNorm g ⊤ μ := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ),
      ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx1 hx2
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable,
      eLpNorm_exponent_top hg.aestronglyMeasurable]
    simpa [eNorm_mul] using mul_le_mul' hx1 hx2
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := ⊤) (μ := μ) le_top
    hmul.aestronglyMeasurable
  rw [measure_univ, ENNReal.one_rpow, mul_one,
    eLpNorm_exponent_top hmul.aestronglyMeasurable] at hle
  rw [Lp.norm_toLp]
  simpa [ENNReal.toReal_mul] using (ENNReal.toReal_le_toReal
    (hmul.mono_exponent le_top).eLpNorm_lt_top.ne
    (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne)).mpr
      (hle.trans (essSup_le_of_ae_le _ hae))
end AbelianKoopmanBasic

section AbelianKoopman
variable {G X : Type*} [AddCommGroup G] [MeasurableSpace X] {μ : Measure X}

@[simp] lemma koopmanOp_zero {T : G → X → X} (hT_zero : T 0 = id)
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) (v : Lp ℂ 2 μ) : koopmanOp T hT_mp 0 v = v :=
  Lp.ext <| (coeFn_koopmanOp T hT_mp 0 v).trans (Eventually.of_forall fun x ↦ by rw [hT_zero]; rfl)
/-- Homomorphism law `koopmanOp T hT_mp (g₁ + g₂) v = U_{g₁} (U_{g₂} v)`. -/
lemma koopmanOp_add {T : G → X → X} (hT_add : ∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂)
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) (g₁ g₂ : G) (v : Lp ℂ 2 μ) :
    koopmanOp T hT_mp (g₁ + g₂) v = koopmanOp T hT_mp g₁ (koopmanOp T hT_mp g₂ v) := by
  apply Lp.ext
  filter_upwards [coeFn_koopmanOp T hT_mp (g₁ + g₂) v,
    coeFn_koopmanOp T hT_mp g₁ (koopmanOp T hT_mp g₂ v),
    (hT_mp g₁).quasiMeasurePreserving.ae_eq_comp (coeFn_koopmanOp T hT_mp g₂ v)] with x h1 h2 h3
  dsimp only [Function.comp_apply] at h3
  rw [h1, h2, h3]; change v (T (g₁ + g₂) x) = v ((T g₂ ∘ T g₁) x)
  rw [← hT_add g₂ g₁, add_comm g₂ g₁]
/-- Unitary adjoint law `⟪U_g u, v⟫_ℂ = ⟪u, U_{-g} v⟫_ℂ`. -/
lemma inner_koopmanOp_left {T : G → X → X} (hT_zero : T 0 = id)
    (hT_add : ∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (g : G) (u v : Lp ℂ 2 μ) :
    ⟪koopmanOp T hT_mp g u, v⟫_ℂ = ⟪u, koopmanOp T hT_mp (-g) v⟫_ℂ := by
  conv_lhs => rw [← koopmanOp_zero hT_zero hT_mp v, ← add_neg_cancel g, koopmanOp_add hT_add]
  exact (koopmanOp T hT_mp g).inner_map_map u (koopmanOp T hT_mp (-g) v)

/-- Closed subspace of `Lp ℂ 2 μ` fixed by `g ↦ koopmanOp T hT_mp (φ g)`. -/
def abelianFixedSubspace (T : G → X → X) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (φ : G →+ G) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {w : Lp ℂ 2 μ | ∀ g : G, koopmanOp T hT_mp (φ g) w = w}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero _
  smul_mem' c _ ha g := by rw [map_smul, ha g]
/-- Definitional unfolding of `MeasureTheory.abelianFixedSubspace`. -/
lemma abelianFixedSubspace_def (T : G → X → X) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (φ : G →+ G) :
    (abelianFixedSubspace T hT_mp φ : Set (Lp ℂ 2 μ)) =
      {w : Lp ℂ 2 μ | ∀ g : G, koopmanOp T hT_mp (φ g) w = w} := by rfl
@[simp, grind =] lemma mem_abelianFixedSubspace_iff {T : G → X → X}
    {hT_mp : ∀ g, MeasurePreserving (T g) μ μ} {φ : G →+ G} {w : Lp ℂ 2 μ} :
    w ∈ abelianFixedSubspace T hT_mp φ ↔ ∀ g : G, koopmanOp T hT_mp (φ g) w = w := by rfl
instance instHasOrthogonalProjectionAbelianFixedSubspace (T : G → X → X)
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) (φ : G →+ G) :
    (abelianFixedSubspace T hT_mp φ).HasOrthogonalProjection := by
  have hclosed : IsClosed ((abelianFixedSubspace T hT_mp φ : Submodule ℂ (Lp ℂ 2 μ)) :
      Set (Lp ℂ 2 μ)) := by
    rw [abelianFixedSubspace_def, show {w : Lp ℂ 2 μ | ∀ g : G, koopmanOp T hT_mp (φ g) w = w} =
      ⋂ g : G, {w : Lp ℂ 2 μ | koopmanOp T hT_mp (φ g) w = w} by ext w; simp]
    exact isClosed_iInter fun g ↦ isClosed_eq (koopmanOp T hT_mp (φ g)).continuous continuous_id
  exact hclosed.completeSpace_coe |> fun _ ↦ Submodule.HasOrthogonalProjection.ofCompleteSpace _
/-- **Følner Mean Ergodic Theorem for a homomorphism `φ : G →+ G`**. -/
theorem hasAddUCLim_koopman_hom {T : G → X → X} (hT_zero : T 0 = id)
    (hT_add : ∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (φ : G →+ G) (v : Lp ℂ 2 μ) :
    HasAddUCLim (fun g : G ↦ koopmanOp T hT_mp (φ g) v)
      ((abelianFixedSubspace T hT_mp φ).starProjection v) :=
  hasAddUCLim_unitary_starProjection (fun g ↦ koopmanOp T hT_mp (φ g))
    (fun w ↦ by rw [map_zero, koopmanOp_zero hT_zero])
    (fun g₁ g₂ w ↦ by rw [map_add, koopmanOp_add hT_add])
    (abelianFixedSubspace T hT_mp φ) (fun _ ↦ mem_abelianFixedSubspace_iff) v

/-- For an ergodic `G`-action on a probability space, every joint eigenvector `v` has constant
modulus equal to `‖v‖` almost everywhere. -/
theorem ae_norm_eq_norm_of_koopman_eigenvector [IsProbabilityMeasure μ] [TopologicalSpace G]
    {T : G → X → X} (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1) {χ : PontryaginDual (Multiplicative G)} {v : Lp ℂ 2 μ}
    (hv : ∀ g : G, koopmanOp T hT_mp g v = (χ (Multiplicative.ofAdd g) : ℂ) • v) :
    ∀ᵐ x ∂μ, ‖v x‖ = ‖v‖ := by
  have hinv (g : G) : (fun x ↦ ‖v x‖) ∘ T g =ᵐ[μ] fun x ↦ ‖v x‖ :=
    ((coeFn_koopmanOp T hT_mp g v).symm.trans (hv g ▸ Lp.coeFn_smul _ v)).mono fun x hx ↦ by
      dsimp only [Function.comp_apply] at hx ⊢
      rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  obtain ⟨r, hr⟩ := ae_eq_const_of_forall_comp_ae_eq hT_mp hT_erg
    (Lp.aestronglyMeasurable v).norm hinv
  have hr_nn : 0 ≤ r := by
    obtain ⟨x, hx⟩ := hr.exists; change ‖v x‖ = r at hx; linarith [norm_nonneg (v x)]
  have hsq : ‖v‖ ^ 2 = r ^ 2 := by
    have hL2 : ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
      have hre := inner_self_eq_norm_sq (𝕜 := ℂ) v; rw [L2.inner_def] at hre
      have heq : (fun x ↦ inner ℂ (v x) (v x)) = fun x ↦ ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
        ext x; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; exact (Complex.ofReal_pow ‖v x‖ 2).symm
      have hof : ∫ x, ((‖v x‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ x, ‖v x‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
      rw [heq, hof] at hre; simpa using hre.symm
    rw [hL2, integral_congr_ae (hr.mono fun x hx ↦ by change ‖v x‖ = r at hx; rw [hx]),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hreq : r = ‖v‖ := by nlinarith [norm_nonneg v]
  exact hr.mono fun x hx ↦ (hx : ‖v x‖ = r).trans hreq

/-- **Simplicity of joint eigenspaces**: any two joint eigenvectors `v, w` for `χ` with `v ≠ 0`
satisfy `w = c • v`. -/
theorem exists_smul_of_koopman_eigenvector [IsProbabilityMeasure μ] [TopologicalSpace G]
    {T : G → X → X} (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1) {χ : PontryaginDual (Multiplicative G)} {v w : Lp ℂ 2 μ} (hv0 : v ≠ 0)
    (hv : ∀ g : G, koopmanOp T hT_mp g v = (χ (Multiplicative.ofAdd g) : ℂ) • v)
    (hw : ∀ g : G, koopmanOp T hT_mp g w = (χ (Multiplicative.ofAdd g) : ℂ) • w) :
    ∃ c : ℂ, w = c • v := by
  have hnorm := ae_norm_eq_norm_of_koopman_eigenvector hT_mp hT_erg hv
  have hinv (g : G) : (fun x ↦ w x * conj (v x)) ∘ T g =ᵐ[μ] fun x ↦ w x * conj (v x) := by
    filter_upwards [(coeFn_koopmanOp T hT_mp g v).symm.trans (hv g ▸ Lp.coeFn_smul _ v),
      (coeFn_koopmanOp T hT_mp g w).symm.trans (hw g ▸ Lp.coeFn_smul _ w)] with x hxv hxw
    dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hxv hxw ⊢
    rw [hxw, hxv, map_mul]
    have h1 : (χ (Multiplicative.ofAdd g) : ℂ) * conj (χ (Multiplicative.ofAdd g) : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]; norm_num
    linear_combination (w x * conj (v x)) * h1
  obtain ⟨b, hb⟩ := ae_eq_const_of_forall_comp_ae_eq hT_mp hT_erg
    ((Lp.aestronglyMeasurable w).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v))) hinv
  let c : ℂ := b * ((‖v‖ : ℂ) ^ 2)⁻¹
  refine ⟨c, Lp.ext ?_⟩
  have hr2 : ((‖v‖ : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv0))
  filter_upwards [hb, hnorm, Lp.coeFn_smul c v] with x hbx hnx hsm
  dsimp only [Pi.mul_apply, Function.const_apply] at hbx
  rw [hsm, Pi.smul_apply, smul_eq_mul]
  have hvv : conj (v x) * v x = (‖v‖ : ℂ) ^ 2 := by rw [mul_comm, Complex.mul_conj', hnx]
  calc w x = w x * ((conj (v x) * v x) * ((‖v‖ : ℂ) ^ 2)⁻¹) := by
        rw [hvv, mul_inv_cancel₀ hr2, mul_one]
    _ = (w x * conj (v x)) * ((‖v‖ : ℂ) ^ 2)⁻¹ * v x := by ring
    _ = c * v x := by rw [hbx]

/-- **Orthogonality of distinct joint eigenspaces**. -/
theorem inner_eq_zero_of_koopman_eigenvector_ne [TopologicalSpace G] {T : G → X → X}
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    {χ₁ χ₂ : PontryaginDual (Multiplicative G)} (hne : χ₁ ≠ χ₂) {u v : Lp ℂ 2 μ}
    (hu : ∀ g : G, koopmanOp T hT_mp g u = (χ₁ (Multiplicative.ofAdd g) : ℂ) • u)
    (hv : ∀ g : G, koopmanOp T hT_mp g v = (χ₂ (Multiplicative.ofAdd g) : ℂ) • v) :
    ⟪u, v⟫_ℂ = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : G, χ₁ (Multiplicative.ofAdd g) ≠ χ₂ (Multiplicative.ofAdd g) := by
    by_contra! hall; exact hne (PontryaginDual.ext fun g ↦ hall g.toAdd)
  have hiso := (koopmanOp T hT_mp g).inner_map_map u v
  rw [hu g, hv g, inner_smul_left, inner_smul_right, ← mul_assoc] at hiso
  have hne1 : conj (χ₁ (Multiplicative.ofAdd g) : ℂ) * (χ₂ (Multiplicative.ofAdd g) : ℂ) ≠ 1 := by
    intro h1; apply hg; apply Subtype.ext
    have hc : (χ₁ (Multiplicative.ofAdd g) : ℂ) * conj (χ₁ (Multiplicative.ofAdd g) : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]; norm_num
    calc (χ₁ (Multiplicative.ofAdd g) : ℂ)
        = (χ₁ (Multiplicative.ofAdd g) : ℂ) *
            (conj (χ₁ (Multiplicative.ofAdd g) : ℂ) * (χ₂ (Multiplicative.ofAdd g) : ℂ)) := by
          rw [h1, mul_one]
      _ = ((χ₁ (Multiplicative.ofAdd g) : ℂ) * conj (χ₁ (Multiplicative.ofAdd g) : ℂ)) *
            (χ₂ (Multiplicative.ofAdd g) : ℂ) := (mul_assoc _ _ _).symm
      _ = (χ₂ (Multiplicative.ofAdd g) : ℂ) := by rw [hc, one_mul]
  exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, hiso, sub_self] :
    (1 - conj (χ₁ (Multiplicative.ofAdd g) : ℂ) * (χ₂ (Multiplicative.ofAdd g) : ℂ)) *
      ⟪u, v⟫_ℂ = 0)).resolve_left (sub_ne_zero.mpr hne1.symm)

/-- The **abelian eigenvalue subgroup** `ℰ(X, μ, T) ≤ PontryaginDual (Multiplicative G)`. -/
def abelianEigenvalueSubgroup [IsProbabilityMeasure μ] [TopologicalSpace G]
    (T : G → X → X) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1) : Subgroup (PontryaginDual (Multiplicative G)) where
  carrier := {χ | ∃ v : Lp ℂ 2 μ, v ≠ 0 ∧
    ∀ g : G, koopmanOp T hT_mp g v = (χ (Multiplicative.ofAdd g) : ℂ) • v}
  one_mem' := by
    refine ⟨Lp.const 2 μ (1 : ℂ), fun h0 ↦ one_ne_zero (by
      obtain ⟨_, hx⟩ := ((Lp.coeFn_const 2 μ (1 : ℂ)).symm.trans
        ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero ℂ 2 μ))).exists; exact hx), fun g ↦ Lp.ext ?_⟩
    rw [PontryaginDual.one_apply, Circle.coe_one, one_smul]
    filter_upwards [coeFn_koopmanOp T hT_mp g (Lp.const 2 μ (1 : ℂ)),
      (hT_mp g).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_const 2 μ (1 : ℂ)),
      Lp.coeFn_const 2 μ (1 : ℂ)] with x h1 h2 h3
    dsimp only [Function.comp_apply, Function.const_apply] at h2 h3; rw [h1, h2, h3]
  mul_mem' {χ₁ χ₂} h₁ h₂ := by
    rcases h₁ with ⟨v₁, hv₁0, hv₁⟩; rcases h₂ with ⟨v₂, hv₂0, hv₂⟩
    have hn₁ := ae_norm_eq_norm_of_koopman_eigenvector hT_mp hT_erg hv₁
    have hn₂ := ae_norm_eq_norm_of_koopman_eigenvector hT_mp hT_erg hv₂
    have hmem : MemLp (fun x ↦ v₁ x * v₂ x) 2 μ :=
      (memLp_top_of_bound ((Lp.aestronglyMeasurable v₁).mul (Lp.aestronglyMeasurable v₂))
        (‖v₁‖ * ‖v₂‖) (by
          filter_upwards [hn₁, hn₂] with x hx1 hx2
          change ‖v₁ x * v₂ x‖ ≤ ‖v₁‖ * ‖v₂‖; rw [norm_mul, hx1, hx2])).mono_exponent le_top
    refine ⟨hmem.toLp (fun x ↦ v₁ x * v₂ x), fun h0 ↦ ?_, fun g ↦ Lp.ext ?_⟩
    · have hpos : 0 < ‖v₁‖ * ‖v₂‖ := mul_pos (norm_pos_iff.mpr hv₁0) (norm_pos_iff.mpr hv₂0)
      obtain ⟨x, ⟨hx0, hx1⟩, hx2⟩ := (((hmem.coeFn_toLp.symm.trans
        ((Lp.ext_iff.mp h0).trans (Lp.coeFn_zero ℂ 2 μ))).and hn₁).and hn₂).exists
      dsimp only [Pi.zero_apply] at hx0
      exact hpos.ne' (by rw [← hx1, ← hx2, ← norm_mul, hx0, norm_zero])
    · filter_upwards [coeFn_koopmanOp T hT_mp g (hmem.toLp _),
        (hT_mp g).quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp,
        (coeFn_koopmanOp T hT_mp g v₁).symm.trans (hv₁ g ▸ Lp.coeFn_smul _ v₁),
        (coeFn_koopmanOp T hT_mp g v₂).symm.trans (hv₂ g ▸ Lp.coeFn_smul _ v₂),
        Lp.coeFn_smul (((χ₁ * χ₂) (Multiplicative.ofAdd g) : Circle) : ℂ) (hmem.toLp _),
        hmem.coeFn_toLp] with x h1 h2 hv1x hv2x hsm hto
      dsimp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 hv1x hv2x hsm hto ⊢
      rw [h1, h2, hv1x, hv2x, hsm, hto]
      change (χ₁ (Multiplicative.ofAdd g) : ℂ) * v₁ x * ((χ₂ (Multiplicative.ofAdd g) : ℂ) * v₂ x) =
        (((χ₁ (Multiplicative.ofAdd g) * χ₂ (Multiplicative.ofAdd g) : Circle) : ℂ)) * (v₁ x * v₂ x)
      rw [Circle.coe_mul]; ring
  inv_mem' {χ} := fun ⟨v, hv0, hv⟩ ↦ ⟨star v, fun h0 ↦ hv0 (by simpa using congrArg star h0),
    fun g ↦ by rw [koopmanOp_star, hv g, star_smul, RCLike.star_def, ← Circle.coe_inv_eq_conj]; rfl⟩

/-- Definitional unfolding of `MeasureTheory.abelianEigenvalueSubgroup`. -/
theorem abelianEigenvalueSubgroup_def [IsProbabilityMeasure μ] [TopologicalSpace G]
    (T : G → X → X) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1) :
    (abelianEigenvalueSubgroup T hT_mp hT_erg : Set (PontryaginDual (Multiplicative G))) =
      {χ | ∃ v : Lp ℂ 2 μ, v ≠ 0 ∧
        ∀ g : G, koopmanOp T hT_mp g v = (χ (Multiplicative.ofAdd g) : ℂ) • v} := by
  rw [abelianEigenvalueSubgroup]; rfl

@[simp, grind =] lemma mem_abelianEigenvalueSubgroup_iff [IsProbabilityMeasure μ]
    [TopologicalSpace G] {T : G → X → X} {hT_mp : ∀ g, MeasurePreserving (T g) μ μ}
    {hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1} {χ : PontryaginDual (Multiplicative G)} :
    χ ∈ abelianEigenvalueSubgroup T hT_mp hT_erg ↔
      ∃ v : Lp ℂ 2 μ, v ≠ 0 ∧
        ∀ g : G, koopmanOp T hT_mp g v = (χ (Multiplicative.ofAdd g) : ℂ) • v := by rfl

/-- On a separable `L²` probability space, the abelian eigenvalue subgroup is countable. -/
theorem countable_abelianEigenvalueSubgroup [IsProbabilityMeasure μ] [SeparableSpace (Lp ℂ 2 μ)]
    [TopologicalSpace G] {T : G → X → X} (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1) : Countable (abelianEigenvalueSubgroup T hT_mp hT_erg) := by
  have hex (χ : abelianEigenvalueSubgroup T hT_mp hT_erg) :
      ∃ e : Lp ℂ 2 μ, ‖e‖ = 1 ∧
        ∀ g : G, koopmanOp T hT_mp g e = (χ.val (Multiplicative.ofAdd g) : ℂ) • e := by
    obtain ⟨v, hv0, hv⟩ := χ.property
    refine ⟨(‖v‖ : ℂ)⁻¹ • v, ?_, fun g ↦ by rw [map_smul, hv g, smul_comm]⟩
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  choose e he_norm he_eig using hex
  have hdisj : Pairwise fun χ₁ χ₂ : abelianEigenvalueSubgroup T hT_mp hT_erg ↦
      Disjoint (Metric.ball (e χ₁) (1 / 2)) (Metric.ball (e χ₂) (1 / 2)) := by
    intro χ₁ χ₂ hne; rw [Set.disjoint_left]; intro z hz1 hz2
    have hdist : dist (e χ₁) (e χ₂) < 1 := (dist_triangle_left (e χ₁) (e χ₂) z).trans_lt
      (by have := Metric.mem_ball.mp hz1; have := Metric.mem_ball.mp hz2; linarith)
    have horth := inner_eq_zero_of_koopman_eigenvector_ne hT_mp (Subtype.coe_ne_coe.mpr hne)
      (he_eig χ₁) (he_eig χ₂)
    have hsq : dist (e χ₁) (e χ₂) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq (𝕜 := ℂ), horth, map_zero, mul_zero, sub_zero,
        he_norm χ₁, he_norm χ₂]; norm_num
    nlinarith [dist_nonneg (x := e χ₁) (y := e χ₂)]
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Lp ℂ 2 μ)
  have hex_nat (χ : abelianEigenvalueSubgroup T hT_mp hT_erg) :
      ∃ n : ℕ, d n ∈ Metric.ball (e χ) (1 / 2) := by
    obtain ⟨_, hball, ⟨n, rfl⟩⟩ := hd.inter_open_nonempty (Metric.ball (e χ) (1 / 2))
      Metric.isOpen_ball ⟨e χ, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨n, hball⟩
  choose f hf using hex_nat
  refine Function.Injective.countable (f := f) fun χ₁ χ₂ h ↦ ?_
  by_contra hne; exact Set.disjoint_left.mp (hdisj hne) (hf χ₁) (h ▸ hf χ₂)

/-- The **abelian Kronecker subspace** `𝒦(G, T, μ) ⊆ Lp ℂ 2 μ`. -/
def abelianKroneckerSubspace [TopologicalSpace G] (T : G → X → X)
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) : Submodule ℂ (Lp ℂ 2 μ) :=
  (Submodule.span ℂ {v : Lp ℂ 2 μ | ∃ χ : PontryaginDual (Multiplicative G),
    ∀ g : G, koopmanOp T hT_mp g v = (χ (Multiplicative.ofAdd g) : ℂ) • v}).topologicalClosure
/-- Definitional unfolding of `MeasureTheory.abelianKroneckerSubspace`. -/
lemma abelianKroneckerSubspace_def [TopologicalSpace G] (T : G → X → X)
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) :
    abelianKroneckerSubspace T hT_mp = (Submodule.span ℂ {v : Lp ℂ 2 μ |
      ∃ χ : PontryaginDual (Multiplicative G),
        ∀ g : G, koopmanOp T hT_mp g v =
          (χ (Multiplicative.ofAdd g) : ℂ) • v}).topologicalClosure := by rfl
instance instHasOrthogonalProjectionAbelianKroneckerSubspace [TopologicalSpace G]
    (T : G → X → X) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) :
    (abelianKroneckerSubspace T hT_mp).HasOrthogonalProjection := by
  rw [abelianKroneckerSubspace_def]
  have hcl : IsClosed (((Submodule.span ℂ {v : Lp ℂ 2 μ | ∃ χ : PontryaginDual (Multiplicative G),
      ∀ g : G, koopmanOp T hT_mp g v = (χ (Multiplicative.ofAdd g) : ℂ) • v}).topologicalClosure :
      Submodule ℂ (Lp ℂ 2 μ)) : Set (Lp ℂ 2 μ)) := Submodule.isClosed_topologicalClosure _
  exact hcl.completeSpace_coe |> fun _ ↦ Submodule.HasOrthogonalProjection.ofCompleteSpace _
/-- Every joint Koopman eigenvector belongs to `abelianKroneckerSubspace`. -/
theorem mem_abelianKroneckerSubspace_of_eigenvector [TopologicalSpace G] {T : G → X → X}
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) {χ : PontryaginDual (Multiplicative G)}
    {v : Lp ℂ 2 μ}
    (hv : ∀ g : G, koopmanOp T hT_mp g v = (χ (Multiplicative.ofAdd g) : ℂ) • v) :
    v ∈ abelianKroneckerSubspace T hT_mp :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨χ, hv⟩)
/-- Orthogonal projection `P_𝒦 : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ` onto `abelianKroneckerSubspace`. -/
def abelianKroneckerProj [TopologicalSpace G] (T : G → X → X)
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (abelianKroneckerSubspace T hT_mp).starProjection
/-- Definitional unfolding of `MeasureTheory.abelianKroneckerProj`. -/
lemma abelianKroneckerProj_def [TopologicalSpace G] (T : G → X → X)
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) :
    abelianKroneckerProj T hT_mp = (abelianKroneckerSubspace T hT_mp).starProjection := by rfl
@[simp] lemma abelianKroneckerProj_mem [TopologicalSpace G] {T : G → X → X}
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) (v : Lp ℂ 2 μ) :
    abelianKroneckerProj T hT_mp v ∈ abelianKroneckerSubspace T hT_mp := by
  rw [abelianKroneckerProj_def]; exact Submodule.starProjection_apply_mem _ v
@[simp] lemma abelianKroneckerProj_eq_self_iff [TopologicalSpace G] {T : G → X → X}
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) {v : Lp ℂ 2 μ} :
    abelianKroneckerProj T hT_mp v = v ↔ v ∈ abelianKroneckerSubspace T hT_mp := by
  rw [abelianKroneckerProj_def]; exact Submodule.starProjection_eq_self_iff
@[simp, grind =] lemma abelianKroneckerProj_eq_zero_iff [TopologicalSpace G] {T : G → X → X}
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) {v : Lp ℂ 2 μ} :
    abelianKroneckerProj T hT_mp v = 0 ↔ v ∈ (abelianKroneckerSubspace T hT_mp)ᗮ := by
  rw [abelianKroneckerProj_def, ← Submodule.ker_starProjection (abelianKroneckerSubspace T hT_mp)]
  rfl
@[simp] lemma sub_abelianKroneckerProj_mem_orthogonal [TopologicalSpace G] {T : G → X → X}
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) (v : Lp ℂ 2 μ) :
    v - abelianKroneckerProj T hT_mp v ∈ (abelianKroneckerSubspace T hT_mp)ᗮ := by
  rw [abelianKroneckerProj_def]; exact Submodule.sub_starProjection_mem_orthogonal v
/-- Characterization of `(abelianKroneckerSubspace T hT_mp)ᗮ` via orthogonality to eigenvectors. -/
theorem mem_abelianKroneckerSubspace_orthogonal_iff [TopologicalSpace G] {T : G → X → X}
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) {v : Lp ℂ 2 μ} :
    v ∈ (abelianKroneckerSubspace T hT_mp)ᗮ ↔
      ∀ (χ : PontryaginDual (Multiplicative G)) (w : Lp ℂ 2 μ),
        (∀ g : G, koopmanOp T hT_mp g w = (χ (Multiplicative.ofAdd g) : ℂ) • w) → ⟪w, v⟫_ℂ = 0 := by
  rw [abelianKroneckerSubspace_def, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  refine ⟨fun hv χ w hw ↦ hv w (Submodule.subset_span ⟨χ, hw⟩), fun hv u hu ↦ ?_⟩
  induction hu using Submodule.span_induction with
  | mem w hw => rcases hw with ⟨χ, hw⟩; exact hv χ w hw
  | zero => exact inner_zero_left v
  | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul _ _ _ ha => rw [inner_smul_left, ha, mul_zero]

private def quotientAddCharToDual [TopologicalSpace G] [DiscreteTopology G] {H : AddSubgroup G}
    [H.FiniteIndex] (ψ : AddChar (G ⧸ H) ℂ) : PontryaginDual (Multiplicative G) where
  toFun g := ⟨ψ (QuotientAddGroup.mk g.toAdd), mem_sphere_zero_iff_norm.mpr (ψ.norm_apply _)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g₁ g₂ := Subtype.ext (by
    change ψ (QuotientAddGroup.mk (g₁.toAdd + g₂.toAdd)) =
      ψ (QuotientAddGroup.mk g₁.toAdd) * ψ (QuotientAddGroup.mk g₂.toAdd)
    rw [QuotientAddGroup.mk_add, AddChar.map_add_eq_mul])
  continuous_toFun := continuous_of_discreteTopology

private lemma exists_quotient_char_decomp [TopologicalSpace G] [DiscreteTopology G]
    {T : G → X → X} (hT_zero : T 0 = id) (hT_add : ∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂)
    (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) {φ : G →+ G} [φ.range.FiniteIndex]
    {w : Lp ℂ 2 μ} (hw : w ∈ abelianFixedSubspace T hT_mp φ) :
    ∃ P : AddChar (G ⧸ φ.range) ℂ → Lp ℂ 2 μ,
      (∀ ψ, P ψ ∈ abelianFixedSubspace T hT_mp φ) ∧
      (∀ ψ g, koopmanOp T hT_mp g (P ψ) =
        (quotientAddCharToDual ψ (Multiplicative.ofAdd g) : ℂ) • P ψ) ∧
      ∑ ψ : AddChar (G ⧸ φ.range) ℂ, P ψ = w := by
  classical
  let Q := G ⧸ φ.range; have _ : Fintype Q := AddSubgroup.fintypeQuotientOfFiniteIndex
  have hcoset (g₁ g₂ : G) (h : QuotientAddGroup.leftRel φ.range g₁ g₂) :
      koopmanOp T hT_mp g₁ w = koopmanOp T hT_mp g₂ w := by
    obtain ⟨k, hk⟩ := QuotientAddGroup.leftRel_apply.mp h
    have hge : g₂ = g₁ + φ k := by have hk' : φ k = -g₁ + g₂ := hk; rw [hk']; abel
    rw [hge, koopmanOp_add hT_add, hw k]
  let actQ : Q → Lp ℂ 2 μ := fun q ↦ Quotient.liftOn' q (fun g ↦ koopmanOp T hT_mp g w) hcoset
  let P (ψ : AddChar Q ℂ) : Lp ℂ 2 μ := ((Fintype.card Q : ℂ)⁻¹) • ∑ q : Q, ψ (-q) • actQ q
  have hPeig (ψ : AddChar Q ℂ) (g : G) : koopmanOp T hT_mp g (P ψ) =
      (quotientAddCharToDual ψ (Multiplicative.ofAdd g) : ℂ) • P ψ := by
    change koopmanOp T hT_mp g (((Fintype.card Q : ℂ)⁻¹) • ∑ q : Q, ψ (-q) • actQ q) =
      ψ (QuotientAddGroup.mk g) • (((Fintype.card Q : ℂ)⁻¹) • ∑ q : Q, ψ (-q) • actQ q)
    rw [map_smul, map_sum]; conv_rhs =>
      rw [smul_comm, Finset.smul_sum, ← Equiv.sum_comp (Equiv.addLeft (QuotientAddGroup.mk g : Q))]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      change koopmanOp T hT_mp g (ψ (-QuotientAddGroup.mk x) • koopmanOp T hT_mp x w) =
        ψ (QuotientAddGroup.mk g) • (ψ (-(QuotientAddGroup.mk g + QuotientAddGroup.mk x)) •
          actQ (QuotientAddGroup.mk g + QuotientAddGroup.mk x))
      rw [map_smul, ← koopmanOp_add hT_add, smul_smul, neg_add, AddChar.map_add_eq_mul,
        ← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
        one_mul]; rfl
  refine ⟨P, fun ψ g ↦ ?_, hPeig, ?_⟩
  · rw [hPeig ψ (φ g)]
    have h0 : (QuotientAddGroup.mk (φ g) : Q) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨g, rfl⟩
    change ψ (QuotientAddGroup.mk (φ g)) • P ψ = P ψ; rw [h0, AddChar.map_zero_eq_one, one_smul]
  · dsimp only [P]; rw [← Finset.smul_sum, Finset.sum_comm]
    have hinner (q : Q) : ∑ ψ : AddChar (G ⧸ φ.range) ℂ, ψ (-q) • actQ q =
        if q = 0 then (Fintype.card Q : ℂ) • actQ q else 0 := by
      rw [← Finset.sum_smul]
      have hsum : ∑ ψ : AddChar (G ⧸ φ.range) ℂ, ψ (-q) =
          if (-q : Q) = 0 then (Fintype.card Q : ℂ) else 0 := by
        convert AddChar.sum_apply_eq_ite (α := Q) (-q)
      rw [hsum]; simp only [neg_eq_zero, ite_smul, zero_smul]
    rw [Finset.sum_congr rfl fun q _ ↦ hinner q, Finset.sum_ite_eq']
    have hmem0 : (0 : Q) ∈ Finset.univ := Finset.mem_univ 0
    simp only [hmem0, ↓reduceIte]
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]
    exact koopmanOp_zero hT_zero hT_mp w

/-- **Finite-index fixed-subspace containment**: for `[φ.range.FiniteIndex]`,
`abelianFixedSubspace T hT_mp φ ≤ abelianKroneckerSubspace T hT_mp`. -/
theorem fixedSubspace_le_abelianKroneckerSubspace_of_finiteIndex [TopologicalSpace G]
    [DiscreteTopology G] {T : G → X → X} (hT_zero : T 0 = id)
    (hT_add : ∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    {φ : G →+ G} [φ.range.FiniteIndex] :
    abelianFixedSubspace T hT_mp φ ≤ abelianKroneckerSubspace T hT_mp := fun w hw ↦ by
  classical
  obtain ⟨P, -, hPeig, hsum⟩ := exists_quotient_char_decomp hT_zero hT_add hT_mp hw
  rw [← hsum]
  exact Submodule.sum_mem _ fun ψ _ ↦ mem_abelianKroneckerSubspace_of_eigenvector hT_mp (hPeig ψ)

/-- Under ergodicity and `[φ.range.FiniteIndex]`, `abelianFixedSubspace T hT_mp φ` admits a finite
orthonormal basis of cardinality `d ≤ φ.range.index` consisting of joint `G`-eigenvectors. -/
theorem exists_orthonormalBasis_abelianFixedSubspace_of_finiteIndex [IsProbabilityMeasure μ]
    [TopologicalSpace G] [DiscreteTopology G] {T : G → X → X} (hT_zero : T 0 = id)
    (hT_add : ∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1) {φ : G →+ G} [φ.range.FiniteIndex] :
    ∃ (d : ℕ) (b : OrthonormalBasis (Fin d) ℂ (abelianFixedSubspace T hT_mp φ)),
      d ≤ φ.range.index ∧ ∀ i : Fin d, ∃ χ : PontryaginDual (Multiplicative G),
        ∀ g : G, koopmanOp T hT_mp g (b i : Lp ℂ 2 μ) =
          (χ (Multiplicative.ofAdd g) : ℂ) • (b i : Lp ℂ 2 μ) := by
  classical
  let Q := G ⧸ φ.range; have _ : Fintype Q := AddSubgroup.fintypeQuotientOfFiniteIndex
  have hinj : Injective (quotientAddCharToDual (H := φ.range)) := fun ψ₁ ψ₂ h ↦ by
    ext q; induction q using QuotientAddGroup.induction_on with
    | H g => exact congrArg Subtype.val (DFunLike.congr_fun h (Multiplicative.ofAdd g))
  let ι := {ψ : AddChar Q ℂ // ∃ v : abelianFixedSubspace T hT_mp φ, v ≠ 0 ∧
    ∀ g : G, koopmanOp T hT_mp g (v : Lp ℂ 2 μ) =
      (quotientAddCharToDual ψ (Multiplicative.ofAdd g) : ℂ) • (v : Lp ℂ 2 μ)}
  have hex (i : ι) : ∃ v : abelianFixedSubspace T hT_mp φ, ‖v‖ = 1 ∧
      ∀ g : G, koopmanOp T hT_mp g (v : Lp ℂ 2 μ) =
        (quotientAddCharToDual i.val (Multiplicative.ofAdd g) : ℂ) • (v : Lp ℂ 2 μ) := by
    obtain ⟨v, hv0, hv⟩ := i.property
    refine ⟨(‖v‖ : ℂ)⁻¹ • v, ?_, fun g ↦ by
      change koopmanOp T hT_mp g ((‖v‖ : ℂ)⁻¹ • (v : Lp ℂ 2 μ)) = _
      rw [map_smul, hv g, smul_comm]; rfl⟩
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  choose vec hvec_norm hvec_eig using hex
  have hortho : Orthonormal ℂ vec := by
    rw [orthonormal_iff_ite]; intro i j
    by_cases hij : i = j
    · subst hij; simp [inner_self_eq_norm_sq_to_K, hvec_norm i]
    · simp only [hij, ↓reduceIte]
      exact inner_eq_zero_of_koopman_eigenvector_ne hT_mp
        (hinj.ne (Subtype.coe_ne_coe.mpr hij)) (hvec_eig i) (hvec_eig j)
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range vec) := fun w _ ↦ by
    obtain ⟨P, hPmem, hPeig, hsum⟩ := exists_quotient_char_decomp hT_zero hT_add hT_mp w.property
    have hsum' : ∑ ψ : AddChar Q ℂ, (⟨P ψ, hPmem ψ⟩ : abelianFixedSubspace T hT_mp φ) = w :=
      Subtype.ext (by rw [Submodule.coe_sum]; exact hsum)
    rw [← hsum']; refine Submodule.sum_mem _ fun ψ _ ↦ ?_
    by_cases h0 : (⟨P ψ, hPmem ψ⟩ : abelianFixedSubspace T hT_mp φ) = 0
    · rw [h0]; exact Submodule.zero_mem _
    · let i : ι := ⟨ψ, ⟨⟨P ψ, hPmem ψ⟩, h0, hPeig ψ⟩⟩
      have hne0 : (vec i : Lp ℂ 2 μ) ≠ 0 :=
        norm_pos_iff.mp (by change 0 < ‖vec i‖; rw [hvec_norm i]; exact zero_lt_one)
      obtain ⟨c, hc⟩ := exists_smul_of_koopman_eigenvector hT_mp hT_erg hne0 (hvec_eig i) (hPeig ψ)
      rw [show (⟨P ψ, hPmem ψ⟩ : abelianFixedSubspace T hT_mp φ) = c • vec i from Subtype.ext hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨i, rfl⟩)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let b : OrthonormalBasis (Fin (Fintype.card ι)) ℂ (abelianFixedSubspace T hT_mp φ) :=
    (OrthonormalBasis.mk hortho hspan).reindex e
  have hcard : Fintype.card ι ≤ φ.range.index := by
    rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card, ← AddChar.card_eq (α := Q)]
    exact Fintype.card_subtype_le _
  refine ⟨Fintype.card ι, b, hcard, fun i ↦ ⟨quotientAddCharToDual (e.symm i).val, ?_⟩⟩
  simpa only [b, OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk] using hvec_eig (e.symm i)

private lemma finiteDimensional_invariant_le_abelianKroneckerSubspace [TopologicalSpace G]
    [DiscreteTopology G] {T : G → X → X} (hT_zero : T 0 = id)
    (hT_add : ∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ) :
    ∀ (n : ℕ) (W : Submodule ℂ (Lp ℂ 2 μ)), FiniteDimensional ℂ W → Module.finrank ℂ W ≤ n →
      (∀ g : G, ∀ w ∈ W, koopmanOp T hT_mp g w ∈ W) →
      W ≤ abelianKroneckerSubspace T hT_mp := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W hWfin hWdim hWinv
    by_cases hbot : W = ⊥
    · rw [hbot]; exact bot_le
    by_cases hscalar : ∀ g : G, ∃ c : ℂ, ∀ w ∈ W, koopmanOp T hT_mp g w = c • w
    · choose c hc using hscalar
      obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hcnorm (g : G) : ‖c g‖ = 1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne) <| by
        have h1 := (koopmanOp T hT_mp g).norm_map w₀
        rw [hc g w₀ hw₀W, norm_smul] at h1; exact h1.trans (one_mul ‖w₀‖).symm
      let χ : PontryaginDual (Multiplicative G) :=
        { toFun g := ⟨c g.toAdd, mem_sphere_zero_iff_norm.mpr (hcnorm g.toAdd)⟩
          map_one' := Subtype.ext <| smul_left_injective ℂ hw₀_ne <| by
            change c 0 • w₀ = (1 : ℂ) • w₀
            rw [← hc 0 w₀ hw₀W, koopmanOp_zero hT_zero, one_smul]
          map_mul' g₁ g₂ := Subtype.ext <| smul_left_injective ℂ hw₀_ne <| by
            change c (g₁.toAdd + g₂.toAdd) • w₀ = (c g₁.toAdd * c g₂.toAdd) • w₀
            rw [← hc (g₁.toAdd + g₂.toAdd) w₀ hw₀W, koopmanOp_add hT_add,
              hc g₂.toAdd w₀ hw₀W, map_smul, hc g₁.toAdd w₀ hw₀W, smul_smul, mul_comm]
          continuous_toFun := continuous_of_discreteTopology }
      exact fun w hw ↦ mem_abelianKroneckerSubspace_of_eigenvector hT_mp (χ := χ) fun g ↦ hc g w hw
    · push Not at hscalar; obtain ⟨g₀, hg₀⟩ := hscalar
      have _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hbot
      obtain ⟨c, hc_ev⟩ := Module.End.exists_eigenvalue
        ((koopmanOp T hT_mp g₀).toLinearMap.restrict (hWinv g₀))
      let W₁ : Submodule ℂ (Lp ℂ 2 μ) :=
        { carrier := {w ∈ W | koopmanOp T hT_mp g₀ w = c • w}
          add_mem' ha hb := ⟨W.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, smul_add]⟩
          zero_mem' := ⟨W.zero_mem, by simp⟩
          smul_mem' a _ hx := ⟨W.smul_mem a hx.1, by rw [map_smul, hx.2, smul_comm]⟩ }
      have hW₁_le : W₁ ≤ W := fun _ hx ↦ hx.1
      have hW₁_ne_bot : W₁ ≠ ⊥ := by
        obtain ⟨⟨v, hvW⟩, hv_eig⟩ := hc_ev.exists_hasEigenvector; intro h0
        have hv1 : v ∈ W₁ := ⟨hvW, congrArg Subtype.val hv_eig.apply_eq_smul⟩
        rw [h0, Submodule.mem_bot] at hv1; exact hv_eig.right (Subtype.ext hv1)
      have hW₁_ne_W : W₁ ≠ W := fun heq ↦ let ⟨w, hwW, hne⟩ := hg₀ c; hne ((heq ▸ hwW : w ∈ W₁).2)
      have hW₁_inv (g : G) : ∀ w ∈ W₁, koopmanOp T hT_mp g w ∈ W₁ := fun w hw ↦
        ⟨hWinv g w hw.1, by
          rw [← koopmanOp_add hT_add, add_comm g₀ g, koopmanOp_add hT_add, hw.2, map_smul]⟩
      let W₂ : Submodule ℂ (Lp ℂ 2 μ) := W ⊓ W₁ᗮ
      have hW₂_inv (g : G) : ∀ w ∈ W₂, koopmanOp T hT_mp g w ∈ W₂ := fun w ⟨hwW, hwO⟩ ↦ by
        refine ⟨hWinv g w hwW, (Submodule.mem_orthogonal W₁ _).mpr fun u hu ↦ ?_⟩
        rw [← neg_neg g, ← inner_koopmanOp_left hT_zero hT_add hT_mp (-g)]
        exact (Submodule.mem_orthogonal W₁ w).mp hwO _ (hW₁_inv (-g) u hu)
      have _ : FiniteDimensional ℂ W₁ := Submodule.finiteDimensional_of_le hW₁_le
      have _ : FiniteDimensional ℂ W₂ := Submodule.finiteDimensional_of_le inf_le_left
      have _ : W₁.HasOrthogonalProjection :=
        (Submodule.isClosed_of_finiteDimensional W₁).completeSpace_coe |>
          fun _ ↦ Submodule.HasOrthogonalProjection.ofCompleteSpace _
      have hsup : W ≤ W₁ ⊔ W₂ := fun w hw ↦ by
        rw [show w = W₁.starProjection w + (w - W₁.starProjection w) from (add_sub_cancel _ _).symm]
        exact Submodule.add_mem_sup (W₁.starProjection_apply_mem w)
          ⟨W.sub_mem hw (hW₁_le (W₁.starProjection_apply_mem w)),
            W₁.sub_starProjection_mem_orthogonal w⟩
      have hW₂_ne_W : W₂ ≠ W := fun heq ↦ by
        obtain ⟨v, hv₁, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW₁_ne_bot
        exact hv0 (inner_self_eq_zero.mp
          ((Submodule.mem_orthogonal W₁ v).mp (heq ▸ hW₁_le hv₁).2 v hv₁))
      exact hsup.trans (sup_le
        (ih _ ((Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hW₁_le hW₁_ne_W)).trans_le
          hWdim) W₁ inferInstance le_rfl hW₁_inv)
        (ih _ ((Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left hW₂_ne_W)).trans_le
          hWdim) W₂ inferInstance le_rfl hW₂_inv))

private lemma inner_star_star_lp' (u v : Lp ℂ 2 μ) : ⟪star u, star v⟫_ℂ = conj ⟪u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_star u, Lp.coeFn_star v] with x hu hv
  rw [hu, hv, Pi.star_apply, Pi.star_apply]; simp [RCLike.inner_apply, map_mul]

/-- **Hilbert–Schmidt weak-mixing criterion**: if `v ∈ (abelianKroneckerSubspace T hT_mp)ᗮ`,
`w : Lp ℂ 2 μ`, and `[φ.range.FiniteIndex]`, then
`HasAddUCLim (fun h : G ↦ ‖⟪v, koopmanOp T hT_mp (φ h) w⟫_ℂ‖ ^ 2) 0`. -/
theorem hasAddUCLim_norm_inner_sq_zero_of_mem_orthogonal [SigmaFinite μ] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G] {T : G → X → X} (hT_zero : T 0 = id)
    (hT_add : ∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    {φ : G →+ G} [φ.range.FiniteIndex] {v : Lp ℂ 2 μ}
    (hv : v ∈ (abelianKroneckerSubspace T hT_mp)ᗮ) (w : Lp ℂ 2 μ) :
    HasAddUCLim (fun h : G ↦ ‖⟪v, koopmanOp T hT_mp (φ h) w⟫_ℂ‖ ^ 2) 0 := by
  let T₂ : G → X × X → X × X := fun g ↦ Prod.map (T g) (T g)
  have hT₂_zero : T₂ 0 = id := by ext ⟨x, y⟩ <;> simp [T₂, hT_zero]
  have hT₂_add (g₁ g₂ : G) : T₂ (g₁ + g₂) = T₂ g₁ ∘ T₂ g₂ := by ext ⟨x, y⟩ <;> simp [T₂, hT_add]
  have hT₂_mp (g : G) : MeasurePreserving (T₂ g) (μ.prod μ) (μ.prod μ) := (hT_mp g).prod (hT_mp g)
  let I₂ := abelianFixedSubspace T₂ hT₂_mp φ
  let K : Lp ℂ 2 (μ.prod μ) := I₂.starProjection (Lp.prodMul w (star w))
  let A : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := hilbertSchmidtKernelOp K
  have hK_met := hasAddUCLim_koopman_hom hT₂_zero hT₂_add hT₂_mp φ (Lp.prodMul w (star w))
  have hK_inv (g : G) : koopmanOp T₂ hT₂_mp (φ g) K = K :=
    (mem_abelianFixedSubspace_iff.mp (I₂.starProjection_apply_mem _)) g
  have hlim_inner (u : Lp ℂ 2 μ) :
      HasAddUCLim (fun h : G ↦ ((‖⟪u, koopmanOp T hT_mp (φ h) w⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ⟪A u, u⟫_ℂ := by
    have h1 := hK_met.map_clm ((innerSL ℂ (Lp.prodMul u (star u))).restrictScalars ℝ)
    change HasAddUCLim _ ⟪Lp.prodMul u (star u), K⟫_ℂ at h1
    rw [← inner_hilbertSchmidtKernelOp K u u] at h1
    refine h1.congr fun h ↦ ?_
    change ⟪Lp.prodMul u (star u),
        Lp.compMeasurePreservingₗᵢ ℂ (T₂ (φ h)) (hT₂_mp (φ h)) (Lp.prodMul w (star w))⟫_ℂ = _
    rw [koopmanOp_prod_prodMul hT_mp, koopmanOp_star hT_mp, Lp.inner_prodMul,
      inner_star_star_lp', Complex.mul_conj', ← Complex.ofReal_pow]
  have hA_symm : (A : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ).IsSymmetric := by
    rw [LinearMap.isSymmetric_iff_inner_map_self_real]; intro u
    exact ((hlim_inner u).unique (((hlim_inner u).map_clm Complex.conjCLE.toContinuousLinearMap
      ).congr fun _ ↦ by simp)).symm
  have hA_comp : IsCompactOperator A := isCompactOperator_hilbertSchmidtKernelOp K
  have hA_comm (g : G) (u : Lp ℂ 2 μ) :
      koopmanOp T hT_mp (φ g) (A u) = A (koopmanOp T hT_mp (φ g) u) := by
    refine ext_inner_right ℂ fun z ↦ ?_
    rw [inner_koopmanOp_left hT_zero hT_add hT_mp, inner_hilbertSchmidtKernelOp,
      inner_hilbertSchmidtKernelOp]
    have hprod : Lp.prodMul (koopmanOp T hT_mp (φ g) u) (star z) =
        koopmanOp T₂ hT₂_mp (φ g) (Lp.prodMul u (star (koopmanOp T hT_mp (-φ g) z))) := by
      change _ = Lp.compMeasurePreservingₗᵢ ℂ (T₂ (φ g)) (hT₂_mp (φ g)) _
      rw [koopmanOp_prod_prodMul hT_mp, koopmanOp_star hT_mp, ← koopmanOp_add hT_add,
        add_neg_cancel, koopmanOp_zero hT_zero]
    rw [hprod]; conv_rhs => rw [← hK_inv g]
    exact ((koopmanOp T₂ hT₂_mp (φ g)).inner_map_map _ _).symm
  have heig_le (c : ℂ) (hc : c ≠ 0) :
      Module.End.eigenspace (A : Module.End ℂ (Lp ℂ 2 μ)) c ≤ abelianKroneckerSubspace T hT_mp := by
    let Ec := Module.End.eigenspace (A : Module.End ℂ (Lp ℂ 2 μ)) c
    have _ : FiniteDimensional ℂ Ec :=
      ContinuousLinearMap.finite_dimensional_eigenspace hA_comp c hc
    have hEc_inv (g : G) : ∀ u ∈ Ec, koopmanOp T hT_mp (φ g) u ∈ Ec := fun u hu ↦ by
      rw [Module.End.mem_eigenspace_iff] at hu ⊢
      change A (koopmanOp T hT_mp (φ g) u) = c • koopmanOp T hT_mp (φ g) u
      rw [← hA_comm g u, show A u = c • u from hu, map_smul]
    classical
    let Q := G ⧸ φ.range; have _ : Fintype Q := AddSubgroup.fintypeQuotientOfFiniteIndex
    let rep : Q → G := Quotient.out
    let W : Submodule ℂ (Lp ℂ 2 μ) :=
      ⨆ q : Q, Submodule.map (koopmanOp T hT_mp (rep q)).toLinearMap Ec
    have hW_fin : FiniteDimensional ℂ W := by
      have (q : Q) : FiniteDimensional ℂ
          (Submodule.map (koopmanOp T hT_mp (rep q)).toLinearMap Ec) := inferInstance
      exact Submodule.finiteDimensional_iSup _
    have hW_inv (g : G) : ∀ u ∈ W, koopmanOp T hT_mp g u ∈ W := fun u hu ↦ by
      have hsub : Submodule.map (koopmanOp T hT_mp g).toLinearMap W ≤ W := by
        rw [Submodule.map_iSup]; refine iSup_le fun q ↦ ?_
        let q' : Q := QuotientAddGroup.mk (g + rep q)
        obtain ⟨k, hk⟩ : -rep q' + (g + rep q) ∈ φ.range :=
          QuotientAddGroup.eq.mp (by simp only [q', rep, Quotient.out_eq])
        have hsum : g + rep q = rep q' + φ k := by
          calc g + rep q = rep q' + (-rep q' + (g + rep q)) := by abel
            _ = rep q' + φ k := by rw [hk]
        rintro _ ⟨_, ⟨x, hxEc, rfl⟩, rfl⟩
        refine Submodule.mem_iSup_of_mem q' ⟨koopmanOp T hT_mp (φ k) x, hEc_inv k x hxEc, ?_⟩
        change koopmanOp T hT_mp (rep q') (koopmanOp T hT_mp (φ k) x) =
          koopmanOp T hT_mp g (koopmanOp T hT_mp (rep q) x)
        rw [← koopmanOp_add hT_add, ← koopmanOp_add hT_add, hsum]
      exact hsub ⟨u, hu, rfl⟩
    have hEc_le_W : Ec ≤ W := by
      obtain ⟨k, hk⟩ : -rep (0 : Q) ∈ φ.range :=
        φ.range.neg_mem ((QuotientAddGroup.eq_zero_iff _).mp (Quotient.out_eq (0 : Q)))
      intro x hxEc
      refine Submodule.mem_iSup_of_mem (0 : Q) ⟨koopmanOp T hT_mp (φ k) x, hEc_inv k x hxEc, ?_⟩
      change koopmanOp T hT_mp (rep 0) (koopmanOp T hT_mp (φ k) x) = x
      rw [← koopmanOp_add hT_add, hk, add_neg_cancel, koopmanOp_zero hT_zero]
    exact hEc_le_W.trans (finiteDimensional_invariant_le_abelianKroneckerSubspace hT_zero hT_add
      hT_mp (Module.finrank ℂ W) W hW_fin le_rfl hW_inv)
  have hAv0 : A v = 0 := by
    have hmem : A v ∈ (⨆ c : ℂ, Module.End.eigenspace (A : Module.End ℂ (Lp ℂ 2 μ)) c)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      have hle : (⨆ c : ℂ, Module.End.eigenspace (A : Module.End ℂ (Lp ℂ 2 μ)) c) ≤
          (Submodule.span ℂ {A v})ᗮ := iSup_le fun c y hy ↦ by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
          show ⟪y, A v⟫_ℂ = ⟪A y, v⟫_ℂ from (hA_symm y v).symm,
          show A y = c • y from Module.End.mem_eigenspace_iff.mp hy, inner_smul_left]
        by_cases hc : c = 0
        · simp [hc]
        · rw [(Submodule.mem_orthogonal _ v).mp hv y (heig_le c hc hy), mul_zero]
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp (hle hu)
    rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hA_comp hA_symm,
      Submodule.mem_bot] at hmem
    exact hmem
  have hlim_re := (hlim_inner v).map_clm Complex.reCLM
  rw [hAv0, inner_zero_left, map_zero] at hlim_re
  exact hlim_re.congr fun h ↦ by
    change ((‖⟪v, koopmanOp T hT_mp (φ h) w⟫_ℂ‖ ^ 2 : ℝ) : ℂ).re = _
    exact Complex.ofReal_re _

/-! ### 3. Three-term characteristic-factor theorem (`[abb, Theorem 3.1]`) -/

private lemma hasAddUCLim_threeTerm_L2_zero_of_orth_right [IsProbabilityMeasure μ] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G] {T : G → X → X} (hT_zero : T 0 = id)
    (hT_add : ∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1)
    {φ ψ : G →+ G} [ψ.range.FiniteIndex] [(ψ - φ).range.FiniteIndex]
    {f₁ f₂ : X → ℂ} (hf₁ : MemLp f₁ ⊤ μ) (hf₂ : MemLp f₂ ⊤ μ)
    (hf₂_orth : (hf₂.mono_exponent le_top).toLp f₂ ∈ (abelianKroneckerSubspace T hT_mp)ᗮ) :
    HasAddUCLim (fun g : G ↦
      (((hf₁.comp_measurePreserving (hT_mp (φ g))).mul
        (hf₂.comp_measurePreserving (hT_mp (ψ g)))).mono_exponent (p := 2) le_top).toLp
          (fun x ↦ f₁ (T (φ g) x) * f₂ (T (ψ g) x))) (0 : Lp ℂ 2 μ) := by
  let hfn (g : G) : MemLp (fun x ↦ f₁ (T (φ g) x) * f₂ (T (ψ g) x)) 2 μ :=
    ((hf₁.comp_measurePreserving (hT_mp (φ g))).mul
      (hf₂.comp_measurePreserving (hT_mp (ψ g)))).mono_exponent le_top
  let u (g : G) : Lp ℂ 2 μ := (hfn g).toLp (fun x ↦ f₁ (T (φ g) x) * f₂ (T (ψ g) x))
  have hu_bdd (g : G) : ‖u g‖ ≤ (eLpNorm f₁ ⊤ μ).toReal * (eLpNorm f₂ ⊤ μ).toReal :=
    (eLpNorm_top_mul_le (hf₁.comp_measurePreserving (hT_mp (φ g)))
      (hf₂.comp_measurePreserving (hT_mp (ψ g)))).trans_eq (by
        rw [eLpNorm_comp_measurePreserving hf₁.aestronglyMeasurable (hT_mp (φ g)),
          eLpNorm_comp_measurePreserving hf₂.aestronglyMeasurable (hT_mp (ψ g))])
  let df₁ (h : G) : X → ℂ := fun x ↦ f₁ (T (φ h) x) * conj (f₁ x)
  let df₂ (h : G) : X → ℂ := fun x ↦ conj (f₂ (T (ψ h) x)) * f₂ x
  have hdf₁_top (h : G) : MemLp (df₁ h) ⊤ μ :=
    (hf₁.comp_measurePreserving (hT_mp (φ h))).mul
      ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' hf₁)
  have hdf₂_top (h : G) : MemLp (df₂ h) ⊤ μ :=
    ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp'
      (hf₂.comp_measurePreserving (hT_mp (ψ h)))).mul hf₂
  let w₁ (h : G) : Lp ℂ 2 μ := ((hdf₁_top h).mono_exponent le_top).toLp (df₁ h)
  let w₂ (h : G) : Lp ℂ 2 μ := ((hdf₂_top h).mono_exponent le_top).toLp (df₂ h)
  let I_diff := abelianFixedSubspace T hT_mp (ψ - φ)
  let c (h : G) : ℂ := ⟪w₁ h, I_diff.starProjection (w₂ h)⟫_ℂ
  refine vanDerCorput_folner (u := u) (c := c) hu_bdd (fun h ↦ ?_) ?_
  · refine ((hasAddUCLim_koopman_hom hT_zero hT_add hT_mp (ψ - φ) (w₂ h)).map_clm
      ((innerSL ℂ (w₁ h)).restrictScalars ℝ)).congr fun g ↦ ?_
    change ⟪w₁ h, koopmanOp T hT_mp ((ψ - φ) g) (w₂ h)⟫_ℂ = ⟪u (g + h), u g⟫_ℂ
    have hiso := (koopmanOp T hT_mp (φ g)).inner_map_map (w₁ h)
      (koopmanOp T hT_mp ((ψ - φ) g) (w₂ h))
    rw [← hiso, ← koopmanOp_add hT_add,
      show φ g + (ψ - φ) g = ψ g by simp [AddMonoidHom.sub_apply], L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_koopmanOp T hT_mp (φ g) (w₁ h),
      (hT_mp (φ g)).quasiMeasurePreserving.ae_eq_comp
        ((hdf₁_top h).mono_exponent le_top).coeFn_toLp,
      coeFn_koopmanOp T hT_mp (ψ g) (w₂ h),
      (hT_mp (ψ g)).quasiMeasurePreserving.ae_eq_comp
        ((hdf₂_top h).mono_exponent le_top).coeFn_toLp,
      (hfn (g + h)).coeFn_toLp, (hfn g).coeFn_toLp] with x h1 h2 h3 h4 h5 h6
    dsimp only [Function.comp_apply, df₁, df₂] at h1 h2 h3 h4 h5 h6 ⊢
    rw [h1, h2, h3, h4, h5, h6, RCLike.inner_apply, RCLike.inner_apply]
    have hφ : T (φ (g + h)) x = T (φ h) (T (φ g) x) := by
      rw [map_add, add_comm (φ g), hT_add]; rfl
    have hψ : T (ψ (g + h)) x = T (ψ h) (T (ψ g) x) := by
      rw [map_add, add_comm (ψ g), hT_add]; rfl
    rw [hφ, hψ, map_mul, map_mul, starRingEnd_self_apply]; ring
  · obtain ⟨d, b, -, hb_eig⟩ :=
      exists_orthonormalBasis_abelianFixedSubspace_of_finiteIndex hT_zero hT_add hT_mp hT_erg
        (φ := ψ - φ)
    let e_vec (i : Fin d) : Lp ℂ 2 μ := (b i : Lp ℂ 2 μ)
    have he_norm (i : Fin d) : ∀ᵐ x ∂μ, ‖e_vec i x‖ = 1 := by
      obtain ⟨χ, hχ⟩ := hb_eig i
      have hn := ae_norm_eq_norm_of_koopman_eigenvector hT_mp hT_erg hχ
      rwa [show ‖e_vec i‖ = 1 from b.orthonormal.1 i] at hn
    let C₁ : ℝ := (eLpNorm f₁ ⊤ μ).toReal ^ 2
    have hw₁_bdd (h : G) : ‖w₁ h‖ ≤ C₁ := by
      have h1 : ‖w₁ h‖ ≤ (eLpNorm (f₁ ∘ T (φ h)) ⊤ μ).toReal *
          (eLpNorm (fun x ↦ conj (f₁ x)) ⊤ μ).toReal :=
        eLpNorm_top_mul_le (hf₁.comp_measurePreserving (hT_mp (φ h)))
          ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' hf₁)
      have hconj : eLpNorm (fun x ↦ conj (f₁ x)) ⊤ μ = eLpNorm f₁ ⊤ μ :=
        eLpNorm_congr_norm_ae
          ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' hf₁).aestronglyMeasurable
          hf₁.aestronglyMeasurable (Eventually.of_forall fun x ↦ by simp)
      rw [eLpNorm_comp_measurePreserving hf₁.aestronglyMeasurable (hT_mp (φ h)), hconj, ← sq] at h1
      exact h1
    have hP_repr (h : G) : I_diff.starProjection (w₂ h) =
        ∑ i : Fin d, ⟪e_vec i, w₂ h⟫_ℂ • e_vec i := by
      have hcoe := congrArg Subtype.val (b.sum_repr' (I_diff.orthogonalProjectionOnto (w₂ h))).symm
      rw [Submodule.coe_sum] at hcoe
      refine hcoe.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      change ⟪b i, I_diff.orthogonalProjectionOnto (w₂ h)⟫_ℂ • e_vec i = _; congr 1
      change ⟪e_vec i, I_diff.starProjection (w₂ h)⟫_ℂ = ⟪e_vec i, w₂ h⟫_ℂ
      have horth := (Submodule.mem_orthogonal _ _).mp
        (I_diff.sub_starProjection_mem_orthogonal (w₂ h)) (e_vec i) (b i).property
      rw [inner_sub_right, sub_eq_zero] at horth; exact horth.symm
    have hc_le (h : G) : ‖c h‖ ≤ ∑ i : Fin d, C₁ * ‖⟪e_vec i, w₂ h⟫_ℂ‖ := by
      dsimp only [c]; rw [hP_repr h, inner_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [inner_smul_right, norm_mul]
      calc ‖⟪e_vec i, w₂ h⟫_ℂ‖ * ‖⟪w₁ h, e_vec i⟫_ℂ‖
          ≤ ‖⟪e_vec i, w₂ h⟫_ℂ‖ * (‖w₁ h‖ * ‖e_vec i‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ = ‖w₁ h‖ * ‖⟪e_vec i, w₂ h⟫_ℂ‖ := by
            rw [show ‖e_vec i‖ = 1 from b.orthonormal.1 i, mul_one, mul_comm]
        _ ≤ C₁ * ‖⟪e_vec i, w₂ h⟫_ℂ‖ := mul_le_mul_of_nonneg_right (hw₁_bdd h) (norm_nonneg _)
    have hterm_zero (i : Fin d) : HasAddUCLim (fun h : G ↦ C₁ * ‖⟪e_vec i, w₂ h⟫_ℂ‖) 0 := by
      have hf₂L2 : MemLp f₂ 2 μ := hf₂.mono_exponent le_top
      have hmul_mem : MemLp (fun x ↦ e_vec i x * conj (f₂ x)) 2 μ :=
        ((memLp_top_of_bound (Lp.aestronglyMeasurable _) 1 ((he_norm i).mono fun _ h ↦ h.le)).mul
          ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.comp_memLp' hf₂)).mono_exponent le_top
      let v_i : Lp ℂ 2 μ := hmul_mem.toLp (fun x ↦ e_vec i x * conj (f₂ x))
      have hinner_eq (h : G) : ‖⟪e_vec i, w₂ h⟫_ℂ‖ =
          ‖⟪hf₂L2.toLp f₂, koopmanOp T hT_mp ((-ψ) h) (star v_i)⟫_ℂ‖ := by
        have h1 : ⟪e_vec i, w₂ h⟫_ℂ = ⟪koopmanOp T hT_mp (ψ h) (hf₂L2.toLp f₂), star v_i⟫_ℂ := by
          rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [((hdf₂_top h).mono_exponent le_top).coeFn_toLp,
            coeFn_koopmanOp T hT_mp (ψ h) (hf₂L2.toLp f₂),
            (hT_mp (ψ h)).quasiMeasurePreserving.ae_eq_comp hf₂L2.coeFn_toLp,
            Lp.coeFn_star v_i, hmul_mem.coeFn_toLp] with x hw2 hk1 hk2 hst hv
          dsimp only [Function.comp_apply, df₂, Pi.star_apply] at hw2 hk1 hk2 hst hv ⊢
          rw [hw2, hk1, hk2, hst, hv, RCLike.inner_apply, RCLike.inner_apply, RCLike.star_def,
            map_mul, starRingEnd_self_apply]; ring
        rw [h1, inner_koopmanOp_left hT_zero hT_add hT_mp]; rfl
      have hsq : HasAddUCLim (fun h : G ↦ ‖⟪e_vec i, w₂ h⟫_ℂ‖ ^ 2) 0 := by
        have hfin_neg : (-ψ).range.FiniteIndex := by
          have : (-ψ).range = ψ.range := by
            ext y; exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩,
              fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩⟩
          rw [this]; infer_instance
        exact (hasAddUCLim_norm_inner_sq_zero_of_mem_orthogonal hT_zero hT_add hT_mp
          (φ := -ψ) hf₂_orth (star v_i)).congr fun h ↦ by rw [hinner_eq h]
      have hmul0 := (hasAddUCLim_zero_of_sq (fun _ ↦ norm_nonneg _) hsq).map_clm
        (C₁ • ContinuousLinearMap.id ℝ ℝ)
      rw [map_zero] at hmul0; exact hmul0.congr fun h ↦ by simp [smul_eq_mul]
    have hsum_zero : HasAddUCLim (fun h : G ↦ ∑ i : Fin d, C₁ * ‖⟪e_vec i, w₂ h⟫_ℂ‖) 0 := by
      intro F hF
      have heq (N : ℕ) : ((F N).card : ℝ)⁻¹ • ∑ h ∈ F N, ∑ i : Fin d, C₁ * ‖⟪e_vec i, w₂ h⟫_ℂ‖ =
          ∑ i : Fin d, ((F N).card : ℝ)⁻¹ • ∑ h ∈ F N, C₁ * ‖⟪e_vec i, w₂ h⟫_ℂ‖ := by
        rw [Finset.sum_comm, Finset.smul_sum]
      rw [funext heq]
      simpa only [Finset.sum_const_zero] using tendsto_finset_sum' Finset.univ fun i _ ↦
        hterm_zero i F hF
    exact hasAddUCLim_zero_of_norm_le
      (fun h ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hc_le h) hsum_zero

/-- **`[abb, Theorem 3.1]` (orthogonality vanishing)**: if `φ, ψ : G →+ G` satisfy
`φ.range.FiniteIndex`, `ψ.range.FiniteIndex`, and `(ψ - φ).range.FiniteIndex`, and one of
`f₀, f₁, f₂ ∈ L^∞(μ)` lies in `(abelianKroneckerSubspace T hT_mp)ᗮ`, then
`HasAddUCLim (fun g ↦ ∫ x, f₀ x * f₁ (T (φ g) x) * f₂ (T (ψ g) x) ∂μ) 0`. -/
theorem hasAddUCLim_threeTerm_zero_of_mem_orthogonal [IsProbabilityMeasure μ] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G] {T : G → X → X} (hT_zero : T 0 = id)
    (hT_add : ∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1)
    {φ ψ : G →+ G} [φ.range.FiniteIndex] [ψ.range.FiniteIndex] [(ψ - φ).range.FiniteIndex]
    {f₀ f₁ f₂ : X → ℂ} (hf₀ : MemLp f₀ ⊤ μ) (hf₁ : MemLp f₁ ⊤ μ) (hf₂ : MemLp f₂ ⊤ μ)
    (horth : (hf₀.mono_exponent le_top).toLp f₀ ∈ (abelianKroneckerSubspace T hT_mp)ᗮ ∨
      (hf₁.mono_exponent le_top).toLp f₁ ∈ (abelianKroneckerSubspace T hT_mp)ᗮ ∨
      (hf₂.mono_exponent le_top).toLp f₂ ∈ (abelianKroneckerSubspace T hT_mp)ᗮ) :
    HasAddUCLim (fun g : G ↦ ∫ x, f₀ x * f₁ (T (φ g) x) * f₂ (T (ψ g) x) ∂μ) 0 := by
  have hcase_right : ∀ {α β : G →+ G} [β.range.FiniteIndex] [(β - α).range.FiniteIndex]
      {a₀ a₁ a₂ : X → ℂ} (ha₀ : MemLp a₀ ⊤ μ) (ha₁ : MemLp a₁ ⊤ μ) (ha₂ : MemLp a₂ ⊤ μ),
      (ha₂.mono_exponent le_top).toLp a₂ ∈ (abelianKroneckerSubspace T hT_mp)ᗮ →
      HasAddUCLim (fun g : G ↦ ∫ x, a₀ x * a₁ (T (α g) x) * a₂ (T (β g) x) ∂μ) 0 := by
    intro α β _ _ a₀ a₁ a₂ ha₀ ha₁ ha₂ ha₂_orth
    let a₀_star : Lp ℂ 2 μ := star ((ha₀.mono_exponent le_top).toLp a₀)
    have h1 := (hasAddUCLim_threeTerm_L2_zero_of_orth_right hT_zero hT_add hT_mp hT_erg
      (φ := α) (ψ := β) ha₁ ha₂ ha₂_orth).map_clm ((innerSL ℂ a₀_star).restrictScalars ℝ)
    rw [map_zero] at h1; refine h1.congr fun g ↦ ?_
    change ⟪a₀_star, _⟫_ℂ = _; rw [L2.inner_def]; refine integral_congr_ae ?_
    have hprod_mem : MemLp (fun y ↦ a₁ (T (α g) y) * a₂ (T (β g) y)) 2 μ :=
      ((ha₁.comp_measurePreserving (hT_mp (α g))).mul
        (ha₂.comp_measurePreserving (hT_mp (β g)))).mono_exponent (p := 2) le_top
    filter_upwards [Lp.coeFn_star ((ha₀.mono_exponent le_top).toLp a₀),
      (ha₀.mono_exponent le_top).coeFn_toLp, hprod_mem.coeFn_toLp] with x hst ha0 hprod
    dsimp only [Pi.star_apply] at hst
    rw [hst, ha0, hprod, RCLike.inner_apply, RCLike.star_def, starRingEnd_self_apply]; ring
  rcases horth with h0 | h1 | h2
  · have hφ_neg : (-φ).range.FiniteIndex := by
      have : (-φ).range = φ.range := by
        ext y; exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩, fun ⟨x, hx⟩ ↦ ⟨-x, by simpa using hx⟩⟩
      rw [this]; infer_instance
    have hdiff : (-φ - (ψ - φ)).range.FiniteIndex := by
      have : (-φ - (ψ - φ)).range = ψ.range := by
        ext y; refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩⟩ <;>
          · simp only [AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, map_neg] at hx ⊢
            rw [← hx]; abel
      rw [this]; infer_instance
    refine (hcase_right (α := ψ - φ) (β := -φ) hf₁ hf₂ hf₀ h0).congr fun g ↦ ?_
    let e : X ≃ᵐ X :=
      { toFun := T (φ g), invFun := T (-φ g)
        left_inv x := by
          change (T (-φ g) ∘ T (φ g)) x = x; rw [← hT_add, neg_add_cancel, hT_zero]; rfl
        right_inv x := by
          change (T (φ g) ∘ T (-φ g)) x = x; rw [← hT_add, add_neg_cancel, hT_zero]; rfl
        measurable_toFun := (hT_mp (φ g)).measurable
        measurable_invFun := (hT_mp (-φ g)).measurable }
    have hmp : MeasurePreserving e μ μ := hT_mp (φ g)
    rw [← hmp.integral_comp' (g := fun x ↦ f₁ x * f₂ (T ((ψ - φ) g) x) * f₀ (T ((-φ) g) x))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have h1 : T ((-φ) g) (T (φ g) x) = x := by
      change (T (-φ g) ∘ T (φ g)) x = x; rw [← hT_add, neg_add_cancel, hT_zero]; rfl
    have h2 : T ((ψ - φ) g) (T (φ g) x) = T (ψ g) x := by
      change (T (ψ g - φ g) ∘ T (φ g)) x = _; rw [← hT_add, sub_add_cancel]
    change f₁ (T (φ g) x) * f₂ (T ((ψ - φ) g) (T (φ g) x)) * f₀ (T ((-φ) g) (T (φ g) x)) = _
    rw [h1, h2]; ring
  · have hdiff : (φ - ψ).range.FiniteIndex := by
      have : (φ - ψ).range = (ψ - φ).range := by
        ext y; refine ⟨fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨-x, ?_⟩⟩ <;>
          · simp only [AddMonoidHom.sub_apply, map_neg] at hx ⊢; rw [← hx]; abel
      rw [this]; infer_instance
    exact (hcase_right (α := ψ) (β := φ) hf₀ hf₂ hf₁ h1).congr fun g ↦
      integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  · exact hcase_right (α := φ) (β := ψ) hf₀ hf₁ hf₂ h2

/-- **`[abb, Theorem 3.1]` (characteristic-factor reduction)**: replacing `f₀, f₁, f₂ ∈ L^∞(μ)` by
`L^∞` representatives `p₀, p₁, p₂` of their Kronecker projections `abelianKroneckerProj T hT_mp`
does not change the three-term uniform Cesàro limit. -/
theorem hasAddUCLim_threeTerm_eq_kroneckerProj [IsProbabilityMeasure μ] [Countable G]
    [TopologicalSpace G] [DiscreteTopology G] {T : G → X → X} (hT_zero : T 0 = id)
    (hT_add : ∀ g₁ g₂, T (g₁ + g₂) = T g₁ ∘ T g₂) (hT_mp : ∀ g, MeasurePreserving (T g) μ μ)
    (hT_erg : ∀ E : Set X, MeasurableSet E → (∀ g, μ ((T g ⁻¹' E) ∆ E) = 0) →
      μ E = 0 ∨ μ E = 1)
    {φ ψ : G →+ G} [φ.range.FiniteIndex] [ψ.range.FiniteIndex] [(ψ - φ).range.FiniteIndex]
    {f₀ f₁ f₂ p₀ p₁ p₂ : X → ℂ} (hf₀ : MemLp f₀ ⊤ μ) (hf₁ : MemLp f₁ ⊤ μ) (hf₂ : MemLp f₂ ⊤ μ)
    (hp₀ : MemLp p₀ ⊤ μ) (hp₁ : MemLp p₁ ⊤ μ) (hp₂ : MemLp p₂ ⊤ μ)
    (heq₀ : (hp₀.mono_exponent le_top).toLp p₀ =
      abelianKroneckerProj T hT_mp ((hf₀.mono_exponent le_top).toLp f₀))
    (heq₁ : (hp₁.mono_exponent le_top).toLp p₁ =
      abelianKroneckerProj T hT_mp ((hf₁.mono_exponent le_top).toLp f₁))
    (heq₂ : (hp₂.mono_exponent le_top).toLp p₂ =
      abelianKroneckerProj T hT_mp ((hf₂.mono_exponent le_top).toLp f₂)) :
    HasAddUCLim (fun g : G ↦
      (∫ x, f₀ x * f₁ (T (φ g) x) * f₂ (T (ψ g) x) ∂μ) -
        (∫ x, p₀ x * p₁ (T (φ g) x) * p₂ (T (ψ g) x) ∂μ)) 0 := by
  have horth_sub {f p : X → ℂ} (hf : MemLp f ⊤ μ) (hp : MemLp p ⊤ μ)
      (heq : (hp.mono_exponent le_top).toLp p =
        abelianKroneckerProj T hT_mp ((hf.mono_exponent le_top).toLp f)) :
      ((hf.sub hp).mono_exponent le_top).toLp (f - p) ∈ (abelianKroneckerSubspace T hT_mp)ᗮ := by
    have hto : ((hf.sub hp).mono_exponent le_top).toLp (f - p) =
        (hf.mono_exponent le_top).toLp f -
          abelianKroneckerProj T hT_mp ((hf.mono_exponent le_top).toLp f) := by
      rw [← heq]; apply Lp.ext
      filter_upwards [((hf.sub hp).mono_exponent le_top).coeFn_toLp,
        Lp.coeFn_sub ((hf.mono_exponent le_top).toLp f) ((hp.mono_exponent le_top).toLp p),
        (hf.mono_exponent le_top).coeFn_toLp, (hp.mono_exponent le_top).coeFn_toLp] with
        x hsub hlp h1 h2
      rw [hsub, hlp, Pi.sub_apply, Pi.sub_apply, h1, h2]
    rw [hto]; exact sub_abelianKroneckerProj_mem_orthogonal hT_mp _
  have h1 := hasAddUCLim_threeTerm_zero_of_mem_orthogonal hT_zero hT_add hT_mp hT_erg (φ := φ)
    (ψ := ψ) (hf₀.sub hp₀) hf₁ hf₂ (Or.inl (horth_sub hf₀ hp₀ heq₀))
  have h2 := hasAddUCLim_threeTerm_zero_of_mem_orthogonal hT_zero hT_add hT_mp hT_erg (φ := φ)
    (ψ := ψ) hp₀ (hf₁.sub hp₁) hf₂ (Or.inr (Or.inl (horth_sub hf₁ hp₁ heq₁)))
  have h3 := hasAddUCLim_threeTerm_zero_of_mem_orthogonal hT_zero hT_add hT_mp hT_erg (φ := φ)
    (ψ := ψ) hp₀ hp₁ (hf₂.sub hp₂) (Or.inr (Or.inr (horth_sub hf₂ hp₂ heq₂)))
  have hsum := (h1.add h2).add h3; rw [add_zero, add_zero] at hsum
  have hint {a b c : X → ℂ} (ha : MemLp a ⊤ μ) (hb : MemLp b ⊤ μ) (hc : MemLp c ⊤ μ) (g : G) :
      Integrable (fun x ↦ a x * b (T (φ g) x) * c (T (ψ g) x)) μ :=
    ((ha.mul (r := ⊤) (hb.comp_measurePreserving (hT_mp (φ g)))).mul (r := ⊤)
      (hc.comp_measurePreserving (hT_mp (ψ g)))).integrable le_top
  refine hsum.congr fun g ↦ ?_
  have h12 : Integrable (fun x ↦ (f₀ - p₀) x * f₁ (T (φ g) x) * f₂ (T (ψ g) x) +
      p₀ x * (f₁ - p₁) (T (φ g) x) * f₂ (T (ψ g) x)) μ :=
    (hint (hf₀.sub hp₀) hf₁ hf₂ g).add (hint hp₀ (hf₁.sub hp₁) hf₂ g)
  rw [← integral_add (hint (hf₀.sub hp₀) hf₁ hf₂ g) (hint hp₀ (hf₁.sub hp₁) hf₂ g),
    ← integral_add h12 (hint hp₀ hp₁ (hf₂.sub hp₂) g),
    ← integral_sub (hint hf₀ hf₁ hf₂ g) (hint hp₀ hp₁ hp₂ g)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)

end AbelianKoopman

end MeasureTheory

end
