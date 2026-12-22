module

public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Defs
public import TauCeti.GroupTheory.Amenable.Foelner

import PaperLib.InformationTheory.Entropy.Polymatroid
import TauCeti.GroupTheory.Amenable.Int
import TauCeti.GroupTheory.Amenable.Sequence

/-!
# Right Følner Sequences, Amenable Topological Entropy, and the SFT Entropy Spectrum

Develops right Følner sequences, topological entropy, entropy minimality, and the subshift of finite
type (SFT) entropy spectrum for subshifts `SymbolicDynamics.FullShift.MulSubshift A G` over monoids
and groups (including countable amenable groups via `TauCeti.HasFoelnerSets`).

Because `MulSubshift A G` uses left shifts `(mulShift g x) h = x (g * h)`, the finite-window block
complexity `F ↦ Real.log (Nat.card (admissibleBlocks X F))` is left-invariant. Pairing this with
right Følner sequences `IsRightFoelnerSeq` (converted to and from left Følner sequences via
`F ↦ F⁻¹`), Shearer's combinatorial covering inequality from
`PaperLib.InformationTheory.Entropy.Polymatroid` yields a proof under standard Lean axioms that
along every right Følner sequence `F`, the normalized logarithmic block counts converge to and have
infimum equal to their global infimum over all nonempty finite subsets of `G`.

## Main declarations

* `SymbolicDynamics.FullShift.IsRightFoelnerSeq`, `isRightFoelnerSeq_iff_finset`,
  `IsRightFoelnerSeq.tendsto_card_mul_inv_div_one`,
  `IsRightFoelnerSeq.tendsto_card_atTop_of_infinite`, `isRightFoelnerSeq_of_monotone_subgroup`,
  `hasFoelnerSets_iff_exists_isRightFoelnerSeq`, `exists_exhausting_isRightFoelnerSeq`.
* `SymbolicDynamics.FullShift.MulSubshift.topEntropy`, `log_card_admissibleBlocks_div_le`,
  `MulSubshift.topEntropy_of_finite`, `MulSubshift.tendsto_topEntropy_of_isRightFoelnerSeq`,
  `MulSubshift.topEntropy_eq_iInf_of_isRightFoelnerSeq`.
* `SymbolicDynamics.FullShift.MulSubshift.IsEntropyMinimal`, `MulSubshift.IsSFTEntropyMinimal`,
  `MulSubshift.isEntropyMinimal_iff_isSFTEntropyMinimal`, `sftEntropySet`,
  `mem_sftEntropySet_iff_univ`, `sftEntropySet_congr`.
* `SymbolicDynamics.FullShift.exists_isRightFoelnerSeq_multiplicative_int`,
  `exists_not_isRightFoelnerSeq_multiplicative_int`, `topEntropy_top_bool_multiplicative_int`,
  `topEntropy_top_bool_multiplicative_zmod_two`, `exists_isEntropyMinimal_bool_multiplicative_int`,
  `exists_not_isEntropyMinimal_bool_multiplicative_int`,
  `log_two_mem_and_neg_one_notMem_sftEntropySet_multiplicative_int`.

## References

* Jacob Raymond, *Shifts of Finite Type on Locally Finite Groups*, arXiv:2304.07582 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped BigOperators Pointwise symmDiff Topology

namespace SymbolicDynamics.FullShift

/-! ### 1. Right Følner sequences and countable amenable groups -/

section RightFoelner
variable {G : Type*} [Group G]

/-- A sequence `F : ℕ → Finset G` is a **right Følner sequence** if every `F n` is nonempty and
`|((F n) * g) ∆ F n| / |F n| → 0` for every `g : G`. -/
def IsRightFoelnerSeq (F : ℕ → Finset G) : Prop :=
  (∀ n, (F n).Nonempty) ∧
    ∀ g : G, Tendsto
      (fun n ↦ ((((· * g) '' (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / ((F n).card : ℝ))
      atTop (𝓝 0)

theorem isRightFoelnerSeq_def (F : ℕ → Finset G) :
    IsRightFoelnerSeq F =
      ((∀ n, (F n).Nonempty) ∧ ∀ g : G, Tendsto
        (fun n ↦ ((((· * g) '' (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isRightFoelnerSeq_iff {F : ℕ → Finset G} :
    IsRightFoelnerSeq F ↔
      (∀ n, (F n).Nonempty) ∧ ∀ g : G, Tendsto
        (fun n ↦ ((((· * g) '' (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0) := Iff.rfl

/-- Every set in a right Følner sequence is nonempty. -/
theorem IsRightFoelnerSeq.nonempty {F : ℕ → Finset G} (hF : IsRightFoelnerSeq F) (n : ℕ) :
    (F n).Nonempty := hF.1 n

/-- With `[DecidableEq G]`, `IsRightFoelnerSeq F` is equivalent to the `Finset.image`-based
vanishing relative right-boundary condition. -/
theorem isRightFoelnerSeq_iff_finset [DecidableEq G] {F : ℕ → Finset G} :
    IsRightFoelnerSeq F ↔
      (∀ n, (F n).Nonempty) ∧ ∀ g : G, Tendsto
        (fun n ↦ ((((F n).image (· * g)) ∆ F n).card : ℝ) / ((F n).card : ℝ)) atTop (𝓝 0) := by
  rw [isRightFoelnerSeq_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun g ↦ ?_
  have heq : (fun n ↦ ((((· * g) '' (F n : Set G)) ∆ (F n : Set G)).ncard : ℝ) / ((F n).card : ℝ)) =
      fun n ↦ ((((F n).image (· * g)) ∆ F n).card : ℝ) / ((F n).card : ℝ) := funext fun n ↦ by
    rw [← Finset.coe_image, ← Finset.coe_symmDiff, Set.ncard_coe_finset]
  rw [heq]

/-- Left-translating each term of a right Følner sequence preserves the right Følner property. -/
theorem IsRightFoelnerSeq.smul [DecidableEq G] {F : ℕ → Finset G} (hF : IsRightFoelnerSeq F)
    (a : ℕ → G) : IsRightFoelnerSeq (fun n ↦ a n • F n) := by
  rw [isRightFoelnerSeq_iff_finset] at hF ⊢
  refine ⟨fun n ↦ (hF.1 n).smul_finset, fun g ↦ ?_⟩
  have hcard : ∀ n,
      ((((a n • F n).image (· * g)) ∆ (a n • F n)).card : ℝ) / ((a n • F n).card : ℝ) =
        ((((F n).image (· * g)) ∆ F n).card : ℝ) / ((F n).card : ℝ) := fun n ↦ by
    have hsmul_img : (a n • F n).image (· * g) = a n • ((F n).image (· * g)) := by
      ext x; simp only [Finset.mem_image, Finset.mem_smul_finset, smul_eq_mul]
      exact ⟨fun ⟨_, ⟨y, hy, hyx⟩, hxy⟩ ↦ ⟨y * g, ⟨y, hy, rfl⟩, by rw [← hxy, ← hyx, mul_assoc]⟩,
        fun ⟨_, ⟨y, hy, hyx⟩, hxy⟩ ↦ ⟨a n * y, ⟨y, hy, rfl⟩, by rw [← hxy, ← hyx, mul_assoc]⟩⟩
    rw [hsmul_img, ← Finset.smul_finset_symmDiff, Finset.card_smul_finset, Finset.card_smul_finset]
  simpa only [hcard] using hF.2 g

/-- Along any right Følner sequence `F` and for any nonempty finite set `E`, `|F n * E⁻¹| / |F n|`
converges to `1`. -/
theorem IsRightFoelnerSeq.tendsto_card_mul_inv_div_one [DecidableEq G] {F : ℕ → Finset G}
    (hF : IsRightFoelnerSeq F) {E : Finset G} (hE : E.Nonempty) :
    Tendsto (fun n ↦ ((F n * E⁻¹).card : ℝ) / ((F n).card : ℝ)) atTop (𝓝 1) := by
  rw [isRightFoelnerSeq_iff_finset] at hF
  obtain ⟨e₀, he₀⟩ := hE
  let K : Finset G := E.image (fun e ↦ e⁻¹ * e₀)
  have hlower : ∀ n, (1 : ℝ) ≤ ((F n * E⁻¹).card : ℝ) / ((F n).card : ℝ) := fun n ↦ by
    have hpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.1 n).card_pos
    rw [one_le_div hpos]
    have hsub : (F n).image (· * e₀⁻¹) ⊆ F n * E⁻¹ := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨f, hf, rfl⟩
      exact Finset.mul_mem_mul hf (Finset.mem_inv.mpr ⟨e₀, he₀, rfl⟩)
    exact_mod_cast (Finset.card_image_of_injective (F n) (mul_left_injective e₀⁻¹)).symm.trans_le
      (Finset.card_le_card hsub)
  have hupper : ∀ n, ((F n * E⁻¹).card : ℝ) / ((F n).card : ℝ) ≤
      1 + ∑ k ∈ K, ((((F n).image (· * k)) ∆ F n).card : ℝ) / ((F n).card : ℝ) := fun n ↦ by
    have hpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.1 n).card_pos
    have hsub : (F n * E⁻¹).image (· * e₀) ⊆
        F n ∪ K.biUnion (fun k ↦ ((F n).image (· * k)) ∆ F n) := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_mul.mp hy with ⟨f, hf, z, hz, rfl⟩
      rcases Finset.mem_inv.mp hz with ⟨e, he, rfl⟩
      by_cases hmem : f * e⁻¹ * e₀ ∈ F n
      · exact Finset.mem_union_left _ hmem
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e⁻¹ * e₀,
          Finset.mem_image_of_mem _ he, Finset.mem_symmDiff.mpr (Or.inl ⟨?_, hmem⟩)⟩)
        exact Finset.mem_image.mpr ⟨f, hf, (mul_assoc f e⁻¹ e₀).symm⟩
    have hcard_le : (F n * E⁻¹).card ≤
        (F n).card + ∑ k ∈ K, (((F n).image (· * k)) ∆ F n).card := by
      calc (F n * E⁻¹).card = ((F n * E⁻¹).image (· * e₀)).card :=
            (Finset.card_image_of_injective _ (mul_left_injective e₀)).symm
        _ ≤ (F n ∪ K.biUnion (fun k ↦ ((F n).image (· * k)) ∆ F n)).card :=
            Finset.card_le_card hsub
        _ ≤ (F n).card + (K.biUnion (fun k ↦ ((F n).image (· * k)) ∆ F n)).card :=
            Finset.card_union_le _ _
        _ ≤ (F n).card + ∑ k ∈ K, (((F n).image (· * k)) ∆ F n).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
    have hreal : ((F n * E⁻¹).card : ℝ) ≤
        ((F n).card : ℝ) + ∑ k ∈ K, ((((F n).image (· * k)) ∆ F n).card : ℝ) := by
      exact_mod_cast hcard_le
    rw [div_le_iff₀ hpos, add_mul, one_mul, Finset.sum_mul]
    exact hreal.trans_eq (congrArg _ (Finset.sum_congr rfl fun k _ ↦
      (div_mul_cancel₀ _ hpos.ne').symm))
  have hrhs : Tendsto
      (fun n ↦ (1 : ℝ) + ∑ k ∈ K, ((((F n).image (· * k)) ∆ F n).card : ℝ) / ((F n).card : ℝ))
      atTop (𝓝 1) := by
    have hsum : Tendsto
        (fun n ↦ ∑ k ∈ K, ((((F n).image (· * k)) ∆ F n).card : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0) := by
      induction K using Finset.induction_on with
      | empty => simp
      | @insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]; simpa only [add_zero] using (hF.2 k).add ih
    simpa only [add_zero] using tendsto_const_nhds.add hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs hlower hupper

/-- On an infinite group, the cardinalities of any right Følner sequence diverge to `∞`. -/
theorem IsRightFoelnerSeq.tendsto_card_atTop_of_infinite [Infinite G] {F : ℕ → Finset G}
    (hF : IsRightFoelnerSeq F) : Tendsto (fun n ↦ (F n).card) atTop atTop := by
  classical
  rw [isRightFoelnerSeq_iff_finset] at hF
  rw [tendsto_atTop_atTop]; intro N
  obtain ⟨K, hKcard⟩ := Infinite.exists_subset_card_eq G (N * N)
  have hev : ∀ᶠ n in atTop, ∀ g ∈ K,
      ((((F n).image (· * g)) ∆ F n).card : ℝ) / ((F n).card : ℝ) < 1 :=
    (eventually_all_finset K).2 fun g _ ↦ (hF.2 g).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hev
  refine ⟨M, fun n hn ↦ ?_⟩
  have hKsub : K ⊆ (F n)⁻¹ * F n := fun g hg ↦ by
    have hpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hF.1 n).card_pos
    have hlt : (((F n).image (· * g)) ∆ F n).card < (F n).card := by
      exact_mod_cast (div_lt_one hpos).mp (hM n hn g hg)
    have hinter : (((F n).image (· * g)) ∩ F n).Nonempty := by
      by_contra hempty
      have hdisj : Disjoint ((F n).image (· * g)) (F n) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hempty)
      have hcard : (((F n).image (· * g)) ∆ F n).card = (F n).card + (F n).card := by
        rw [hdisj.symmDiff_eq_sup, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (mul_left_injective g)]
      omega
    obtain ⟨y, hy⟩ := hinter
    rcases Finset.mem_inter.mp hy with ⟨hy_img, hyF⟩
    rcases Finset.mem_image.mp hy_img with ⟨x, hxF, rfl⟩
    rw [show g = x⁻¹ * (x * g) by simp]
    exact Finset.mul_mem_mul (Finset.mem_inv.mpr ⟨x, hxF, rfl⟩) hyF
  have hmul_le : N * N ≤ (F n).card * (F n).card := by
    calc N * N = K.card := hKcard.symm
      _ ≤ ((F n)⁻¹ * F n).card := Finset.card_le_card hKsub
      _ ≤ ((F n)⁻¹).card * (F n).card := Finset.card_mul_le
      _ = (F n).card * (F n).card := by rw [Finset.card_inv]
  by_contra hlt
  have hlt' : (F n).card < N := Nat.lt_of_not_ge hlt
  have : (F n).card * (F n).card < N * N := Nat.mul_lt_mul'' hlt' hlt'
  omega

/-- An increasing exhausting sequence of finite subgroups forms a right Følner sequence. -/
theorem isRightFoelnerSeq_of_monotone_subgroup {H : ℕ → Subgroup G} (hmono : Monotone H)
    (hfin : ∀ n, (H n : Set G).Finite) (htop : ⨆ n, H n = ⊤) :
    IsRightFoelnerSeq (fun n ↦ (hfin n).toFinset) := by
  rw [isRightFoelnerSeq_iff]
  refine ⟨fun n ↦ ⟨1, (hfin n).mem_toFinset.mpr (H n).one_mem⟩, fun g ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Subgroup.mem_iSup_of_directed hmono.directed_le).mp (htop ▸ Subgroup.mem_top g)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hgn : g ∈ H n := hmono hn hN
  have hset : (fun x ↦ x * g) '' ((hfin n).toFinset : Set G) = ((hfin n).toFinset : Set G) := by
    ext x; simp only [Set.Finite.coe_toFinset, Set.mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (H n).mul_mem hy hgn,
      fun hx ↦ ⟨x * g⁻¹, (H n).mul_mem hx ((H n).inv_mem hgn), inv_mul_cancel_right x g⟩⟩
  have hsd : ((fun x ↦ x * g) '' ((hfin n).toFinset : Set G)) ∆
      ((hfin n).toFinset : Set G) = ∅ := by rw [hset, symmDiff_self]; rfl
  change (0 : ℝ) =
    ((((fun x ↦ x * g) '' ((hfin n).toFinset : Set G)) ∆ ((hfin n).toFinset : Set G)).ncard : ℝ) /
      ((hfin n).toFinset.card : ℝ)
  rw [hsd, Set.ncard_empty, Nat.cast_zero, zero_div]

/-- In a finite group, the constant sequence `fun _ ↦ Finset.univ` is a right Følner sequence. -/
theorem isRightFoelnerSeq_const_univ [Fintype G] :
    IsRightFoelnerSeq (fun _ : ℕ ↦ (Finset.univ : Finset G)) := by
  rw [isRightFoelnerSeq_iff]
  refine ⟨fun _ ↦ Finset.univ_nonempty, fun g ↦ ?_⟩
  have hset : (fun x ↦ x * g) '' ((Finset.univ : Finset G) : Set G) = (Finset.univ : Finset G) := by
    ext x; simp only [Finset.coe_univ, Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨x * g⁻¹, inv_mul_cancel_right x g⟩
  have hsd : ((fun x ↦ x * g) '' ((Finset.univ : Finset G) : Set G)) ∆
      ((Finset.univ : Finset G) : Set G) = ∅ := by rw [hset, symmDiff_self]; rfl
  refine tendsto_const_nhds.congr fun _ ↦ ?_
  change (0 : ℝ) = ((((fun x ↦ x * g) '' ((Finset.univ : Finset G) : Set G)) ∆
      ((Finset.univ : Finset G) : Set G)).ncard : ℝ) / ((Finset.univ : Finset G).card : ℝ)
  rw [hsd, Set.ncard_empty, Nat.cast_zero, zero_div]

private lemma card_inv_right_symmDiff [DecidableEq G] (F : Finset G) (g : G) :
    (((F⁻¹).image (· * g)) ∆ F⁻¹).card = ((g⁻¹ • F) ∆ F).card := by
  have himg : (F⁻¹).image (· * g) = (g⁻¹ • F)⁻¹ := by
    ext x; simp only [Finset.mem_image, Finset.mem_inv, Finset.mem_smul_finset, smul_eq_mul]
    exact ⟨fun ⟨_, ⟨y, hy, hyx⟩, hxy⟩ ↦ ⟨g⁻¹ * y, ⟨y, hy, rfl⟩, by simp [← hxy, ← hyx]⟩,
      fun ⟨_, ⟨y, hy, hyx⟩, hxy⟩ ↦ ⟨y⁻¹, ⟨y, hy, rfl⟩, by simp [← hxy, ← hyx]⟩⟩
  have hsd : ((F⁻¹).image (· * g)) ∆ F⁻¹ = ((g⁻¹ • F) ∆ F)⁻¹ := by
    rw [himg]; ext x; simp only [Finset.mem_symmDiff, Finset.mem_inv']
  rw [hsd, Finset.card_inv]

/-- A countable group has counting-measure Følner sets (`TauCeti.HasFoelnerSets G`) iff it admits
a right Følner sequence. -/
theorem hasFoelnerSets_iff_exists_isRightFoelnerSeq [Countable G] :
    TauCeti.HasFoelnerSets G ↔ ∃ F : ℕ → Finset G, IsRightFoelnerSeq F := by
  classical
  rw [TauCeti.hasFoelnerSets_iff_exists_seq]
  constructor
  · rintro ⟨F, hne, hF⟩
    refine ⟨fun n ↦ (F n)⁻¹, isRightFoelnerSeq_iff_finset.mpr ⟨fun n ↦ (hne n).inv, fun g ↦ ?_⟩⟩
    simpa only [card_inv_right_symmDiff, Finset.card_inv] using hF g⁻¹
  · rintro ⟨F, hF⟩
    rw [isRightFoelnerSeq_iff_finset] at hF
    refine ⟨fun n ↦ (F n)⁻¹, fun n ↦ (hF.1 n).inv, fun g ↦ ?_⟩
    have hcard : ∀ n, ((g • (F n)⁻¹) ∆ (F n)⁻¹).card = (((F n).image (· * g⁻¹)) ∆ F n).card :=
      fun n ↦ by simpa only [inv_inv] using (card_inv_right_symmDiff (F n)⁻¹ g⁻¹).symm
    simpa only [hcard, Finset.card_inv] using hF.2 g⁻¹

/-- Every countable group with Følner sets admits a right Følner sequence covering `G`. -/
theorem exists_exhausting_isRightFoelnerSeq [Countable G] (hG : TauCeti.HasFoelnerSets G) :
    ∃ F : ℕ → Finset G, IsRightFoelnerSeq F ∧ ∀ g : G, ∃ n, g ∈ F n := by
  classical
  obtain ⟨F₀, hF₀⟩ := hasFoelnerSets_iff_exists_isRightFoelnerSeq.mp hG
  obtain ⟨e, he⟩ := exists_surjective_nat G
  choose x hx using hF₀.nonempty
  refine ⟨fun n ↦ (e n * (x n)⁻¹) • F₀ n, hF₀.smul _, fun g ↦ ?_⟩
  obtain ⟨n, rfl⟩ := he g
  exact ⟨n, Finset.mem_smul_finset.mpr ⟨x n, hx n, by simp⟩⟩

end RightFoelner

/-! ### 2. Shearer covering and Følner convergence helpers -/

section ShearerHelpers

private lemma card_filter_inv_mul_mem {G : Type*} [Group G] [DecidableEq G] (E F : Finset G)
    (x : F) : ((F * E⁻¹).filter fun g : G ↦ g⁻¹ * x.val ∈ E).card = E.card := by
  have heq : (F * E⁻¹).filter (fun g : G ↦ g⁻¹ * x.val ∈ E) = E.image (fun e ↦ x.val * e⁻¹) := by
    ext g; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨_, hgx⟩ ↦ ⟨g⁻¹ * x.val, hgx, by simp⟩, fun ⟨e, he, hge⟩ ↦
      ⟨hge ▸ Finset.mul_mem_mul x.property (Finset.mem_inv.mpr ⟨e, he, rfl⟩), by simp [← hge, he]⟩⟩
  rw [heq, Finset.card_image_of_injective E fun _ _ h ↦ inv_injective (mul_left_cancel h)]

private lemma tendsto_div_card_sInf_of_isRightFoelnerSeq {G : Type*} [Group G] {φ : Finset G → ℝ}
    (hnn : ∀ F : Finset G, F.Nonempty → 0 ≤ φ F)
    (hsh : ∀ [DecidableEq G] {E F : Finset G}, E.Nonempty → F.Nonempty →
      φ F / (F.card : ℝ) ≤ ((F * E⁻¹).card : ℝ) / (F.card : ℝ) * (φ E / (E.card : ℝ)))
    {F : ℕ → Finset G} (hF : IsRightFoelnerSeq F) :
    Tendsto (fun n ↦ φ (F n) / ((F n).card : ℝ)) atTop
      (𝓝 (sInf {r : ℝ | ∃ E : Finset G, E.Nonempty ∧ r = φ E / (E.card : ℝ)})) := by
  classical
  set S : Set ℝ := {r : ℝ | ∃ E : Finset G, E.Nonempty ∧ r = φ E / (E.card : ℝ)}
  have hS_ne : S.Nonempty := ⟨_, {1}, Finset.singleton_nonempty 1, rfl⟩
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro _ ⟨E, hE, rfl⟩; exact div_nonneg (hnn E hE) (Nat.cast_nonneg _)⟩
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun n ↦
    hb.trans_le (csInf_le hS_bdd ⟨F n, hF.nonempty n, rfl⟩), fun b hb ↦ ?_⟩
  obtain ⟨r, ⟨E, hE, rfl⟩, hrb⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hb
  have hlim : Tendsto (fun n ↦ ((F n * E⁻¹).card : ℝ) / ((F n).card : ℝ) * (φ E / (E.card : ℝ)))
      atTop (𝓝 (φ E / (E.card : ℝ))) := by
    simpa only [one_mul] using (hF.tendsto_card_mul_inv_div_one hE).mul_const (φ E / (E.card : ℝ))
  filter_upwards [hlim.eventually (gt_mem_nhds hrb)] with n hn
  exact (hsh hE (hF.nonempty n)).trans_lt hn

private lemma sInf_eq_iInf_of_tendsto_ge {L : ℝ} {a : ℕ → ℝ} (hge : ∀ n, L ≤ a n)
    (htend : Tendsto a atTop (𝓝 L)) : L = ⨅ n : ℕ, a n := by
  have hbdd : BddBelow (Set.range a) := ⟨L, by rintro _ ⟨n, rfl⟩; exact hge n⟩
  exact le_antisymm (le_ciInf hge) (ge_of_tendsto' htend fun n ↦ ciInf_le hbdd n)

private lemma univ_mul_inv_eq_univ {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {E : Finset G} (hE : E.Nonempty) : (Finset.univ : Finset G) * E⁻¹ = Finset.univ := by
  ext g; simp only [Finset.mem_univ, iff_true]
  obtain ⟨e, he⟩ := hE
  rw [show g = (g * e) * e⁻¹ by simp]
  exact Finset.mul_mem_mul (Finset.mem_univ (g * e)) (Finset.mem_inv.mpr ⟨e, he, rfl⟩)

end ShearerHelpers

/-! ### 3. Amenable topological entropy -/

section TopEntropyMonoid
variable {A G : Type*} [TopologicalSpace A] [Monoid G]

private lemma log_natCard_nonneg (α : Type*) : 0 ≤ Real.log (Nat.card α : ℝ) := by
  rcases Nat.eq_zero_or_pos (Nat.card α) with h0 | hpos
  · simp [h0]
  · exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)

/-- The **topological entropy** of `X : MulSubshift A G`, defined as the infimum of
`Real.log (Nat.card (admissibleBlocks X F)) / F.card` over all nonempty `F : Finset G`. -/
def MulSubshift.topEntropy (X : MulSubshift A G) : ℝ :=
  sInf {r : ℝ | ∃ F : Finset G, F.Nonempty ∧
    r = Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) F)) / (F.card : ℝ)}

theorem MulSubshift.topEntropy_def (X : MulSubshift A G) :
    X.topEntropy = sInf {r : ℝ | ∃ F : Finset G, F.Nonempty ∧
      r = Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) F)) / (F.card : ℝ)} := rfl

private lemma MulSubshift.topEntropySet_bddBelow (X : MulSubshift A G) :
    BddBelow {r : ℝ | ∃ F : Finset G, F.Nonempty ∧
      r = Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) F)) / (F.card : ℝ)} :=
  ⟨0, by rintro _ ⟨_, _, rfl⟩; exact div_nonneg (log_natCard_nonneg _) (Nat.cast_nonneg _)⟩

/-- Topological entropy of any subshift is nonnegative. -/
theorem MulSubshift.topEntropy_nonneg (X : MulSubshift A G) : 0 ≤ X.topEntropy :=
  Real.sInf_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ div_nonneg (log_natCard_nonneg _) (Nat.cast_nonneg _)

/-- For any nonempty finite set `F`, `X.topEntropy ≤ Real.log |L_F(X)| / |F|`. -/
theorem MulSubshift.topEntropy_le_div (X : MulSubshift A G) {F : Finset G} (hF : F.Nonempty) :
    X.topEntropy ≤ Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) F)) / (F.card : ℝ) :=
  csInf_le X.topEntropySet_bddBelow ⟨F, hF, rfl⟩

/-- Lower bound characterization of `MulSubshift.topEntropy`. -/
theorem MulSubshift.le_topEntropy_iff (X : MulSubshift A G) {c : ℝ} :
    c ≤ X.topEntropy ↔ ∀ F : Finset G, F.Nonempty →
      c ≤ Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) F)) / (F.card : ℝ) := by
  rw [MulSubshift.topEntropy_def,
    le_csInf_iff X.topEntropySet_bddBelow ⟨_, {1}, Finset.singleton_nonempty 1, rfl⟩]
  exact ⟨fun h F hF ↦ h _ ⟨F, hF, rfl⟩, fun h _ ⟨F, hF, hr⟩ ↦ hr ▸ h F hF⟩

/-- The empty subshift has topological entropy `0`. -/
@[simp]
theorem MulSubshift.topEntropy_bot : (⊥ : MulSubshift A G).topEntropy = 0 :=
  le_antisymm (by simpa using (⊥ : MulSubshift A G).topEntropy_le_div (Finset.singleton_nonempty 1))
    (⊥ : MulSubshift A G).topEntropy_nonneg

/-- Over a finite alphabet `A`, every subshift satisfies `X.topEntropy ≤ Real.log (Nat.card A)`. -/
theorem MulSubshift.topEntropy_le_log_card [Finite A] (X : MulSubshift A G) :
    X.topEntropy ≤ Real.log (Nat.card A) := by
  have h := X.topEntropy_le_div (Finset.singleton_nonempty (1 : G))
  simp only [Finset.card_singleton, Nat.cast_one, div_one] at h
  refine h.trans ?_
  rcases Nat.eq_zero_or_pos (Nat.card (admissibleBlocks (X : Set (G → A)) {1})) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact log_natCard_nonneg A
  · let _ : Fintype A := Fintype.ofFinite A
    let _ : Fintype (admissibleBlocks (X : Set (G → A)) {1}) := Fintype.ofFinite _
    have hle : Nat.card (admissibleBlocks (X : Set (G → A)) {1}) ≤ Nat.card A := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq
        (Fintype.card_congr (Equiv.funUnique _ A))
    exact Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle)

/-- Over a finite alphabet `A`, topological entropy is monotone under subshift inclusion. -/
theorem MulSubshift.topEntropy_mono [Finite A] {X Y : MulSubshift A G} (hYX : Y ≤ X) :
    Y.topEntropy ≤ X.topEntropy := by
  rcases eq_or_ne Y ⊥ with rfl | hYne
  · simp [X.topEntropy_nonneg]
  · refine (MulSubshift.le_topEntropy_iff X).mpr fun F hF ↦
      (Y.topEntropy_le_div hF).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have _ : Nonempty (admissibleBlocks (Y : Set (G → A)) F) :=
      (admissibleBlocks_nonempty_iff.mpr (MulSubshift.coe_nonempty.mpr hYne)).to_subtype
    let _ : Fintype (admissibleBlocks (Y : Set (G → A)) F) := Fintype.ofFinite _
    let _ : Fintype (admissibleBlocks (X : Set (G → A)) F) := Fintype.ofFinite _
    have hle : Nat.card (admissibleBlocks (Y : Set (G → A)) F) ≤
        Nat.card (admissibleBlocks (X : Set (G → A)) F) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective (Set.inclusion (admissibleBlocks_mono hYX F))
        (Set.inclusion_injective _)
    exact Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr hle)

/-- Any subshift with at most one configuration has topological entropy `0`. -/
theorem MulSubshift.topEntropy_eq_zero_of_subsingleton {X : MulSubshift A G} [Subsingleton X] :
    X.topEntropy = 0 := by
  refine le_antisymm ?_ X.topEntropy_nonneg
  have h := X.topEntropy_le_div (Finset.singleton_nonempty (1 : G))
  have _ : Subsingleton (admissibleBlocks (X : Set (G → A)) {1}) :=
    ⟨fun ⟨_, hw₁⟩ ⟨_, hw₂⟩ ↦ Subtype.ext <| by
      rcases mem_admissibleBlocks_iff.mp hw₁ with ⟨x₁, hx₁, rfl⟩
      rcases mem_admissibleBlocks_iff.mp hw₂ with ⟨x₂, hx₂, rfl⟩
      cases congrArg Subtype.val (Subsingleton.elim (⟨x₁, hx₁⟩ : X) ⟨x₂, hx₂⟩); rfl⟩
  have hlog : Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) {1}) : ℝ) = 0 := by
    rcases isEmpty_or_nonempty (admissibleBlocks (X : Set (G → A)) {1}) with _ | ⟨⟨w⟩⟩
    · simp [Nat.card_of_isEmpty]
    · have _ : Unique (admissibleBlocks (X : Set (G → A)) {1}) :=
        ⟨⟨w⟩, fun _ ↦ Subsingleton.elim _ _⟩
      rw [Nat.card_unique]; simp
  rw [hlog, Finset.card_singleton, Nat.cast_one, div_one] at h; exact h

/-- Every singleton subshift has topological entropy `0`. -/
theorem MulSubshift.topEntropy_singleton_eq_zero {X : MulSubshift A G} {x : G → A}
    (hX : (X : Set (G → A)) = {x}) : X.topEntropy = 0 := by
  have _ : Subsingleton X := ⟨fun ⟨_, hy₁⟩ ⟨_, hy₂⟩ ↦ Subtype.ext <| by
    rw [← SetLike.mem_coe, hX, Set.mem_singleton_iff] at hy₁ hy₂; exact hy₁.trans hy₂.symm⟩
  exact X.topEntropy_eq_zero_of_subsingleton

/-- Over an infinite monoid `G`, every finite subshift has topological entropy `0`. -/
theorem MulSubshift.topEntropy_eq_zero_of_finite_of_infinite [Infinite G] {X : MulSubshift A G}
    (hX : (X : Set (G → A)).Finite) : X.topEntropy = 0 := by
  refine le_antisymm ?_ X.topEntropy_nonneg
  have hbound : ∀ n : ℕ, X.topEntropy ≤ Real.log (Nat.card X : ℝ) / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    obtain ⟨F, hFcard⟩ := Infinite.exists_subset_card_eq G (n + 1)
    have hFne : F.Nonempty := Finset.card_pos.mp (by rw [hFcard]; exact Nat.succ_pos n)
    refine (X.topEntropy_le_div hFne).trans ?_
    rw [hFcard]; refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rcases Nat.eq_zero_or_pos (Nat.card (admissibleBlocks (X : Set (G → A)) F)) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact log_natCard_nonneg X
    · have _ : Finite X := hX.to_subtype
      let _ : Fintype X := Fintype.ofFinite X
      let f : X → admissibleBlocks (X : Set (G → A)) F :=
          fun y ↦ ⟨fun u ↦ y.val u.val, ⟨y.val, y.property, rfl⟩⟩
      have hf : Function.Surjective f := fun ⟨_, hw⟩ ↦ by
        rcases mem_admissibleBlocks_iff.mp hw with ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
      have _ : Finite (admissibleBlocks (X : Set (G → A)) F) := Finite.of_surjective f hf
      let _ : Fintype (admissibleBlocks (X : Set (G → A)) F) := Fintype.ofFinite _
      exact Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr <| by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_surjective f hf)
  have hlim : Tendsto (fun n : ℕ ↦ Real.log (Nat.card X : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact ge_of_tendsto' hlim hbound

/-- Over a finite alphabet `A`, the full shift `⊤` has entropy `Real.log (Nat.card A)`. -/
@[simp]
theorem MulSubshift.topEntropy_top [Finite A] :
    (⊤ : MulSubshift A G).topEntropy = Real.log (Nat.card A) := by
  by_cases hA : Nonempty A
  · refine le_antisymm (⊤ : MulSubshift A G).topEntropy_le_log_card
      ((MulSubshift.le_topEntropy_iff (⊤ : MulSubshift A G)).mpr fun F hF ↦ ?_)
    have hadm : admissibleBlocks ((⊤ : MulSubshift A G) : Set (G → A)) F = Set.univ := by
      ext w
      simp only [mem_admissibleBlocks_iff, MulSubshift.coe_top, Set.mem_univ, true_and, iff_true]
      classical
      exact ⟨fun g ↦ if hg : g ∈ F then w ⟨g, hg⟩ else Classical.arbitrary A,
        funext fun u ↦ dite_eq_left u.property⟩
    have hcard : Nat.card (admissibleBlocks ((⊤ : MulSubshift A G) : Set (G → A)) F) =
        (Nat.card A) ^ F.card := by
      have hFcard : Nat.card F = F.card := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe F
      rw [hadm, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fun, hFcard]
    have hFpos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
    rw [hcard, Nat.cast_pow, Real.log_pow, mul_div_cancel_left₀ _ hFpos.ne']
  · have _ : IsEmpty A := not_nonempty_iff.mp hA
    have hbot : (⊤ : MulSubshift A G) = ⊥ := by ext x; exact (IsEmpty.false (x 1)).elim
    rw [hbot, MulSubshift.topEntropy_bot, Nat.card_of_isEmpty, Nat.cast_zero, Real.log_zero]

end TopEntropyMonoid

section TopEntropyInvariance

/-- Topological entropy is invariant under monoid isomorphisms `G₁ ≃* G₂` and alphabet bijections
`A₁ ≃ A₂`. -/
theorem MulSubshift.topEntropy_eq_of_mulEquiv_equiv {A₁ A₂ G₁ G₂ : Type*}
    [TopologicalSpace A₁] [TopologicalSpace A₂] [Monoid G₁] [Monoid G₂]
    (eG : G₁ ≃* G₂) (eA : A₁ ≃ A₂) {X₁ : MulSubshift A₁ G₁} {X₂ : MulSubshift A₂ G₂}
    (hX : ∀ x : G₁ → A₁, x ∈ X₁ ↔ (fun g₂ ↦ eA (x (eG.symm g₂))) ∈ X₂) :
    X₁.topEntropy = X₂.topEntropy := by
  have hcard : ∀ F₁ : Finset G₁,
      Nat.card (admissibleBlocks (X₁ : Set (G₁ → A₁)) F₁) =
        Nat.card (admissibleBlocks (X₂ : Set (G₂ → A₂)) (F₁.map eG.toEmbedding)) := fun F₁ ↦
    Nat.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨fun u₂ ↦ eA (w ⟨eG.symm u₂.val, by
          rcases Finset.mem_map.mp u₂.property with ⟨g₁, hg₁, hge⟩; simpa [← hge] using hg₁⟩), by
            rcases mem_admissibleBlocks_iff.mp hw with ⟨x, hx, rfl⟩
            exact ⟨fun g₂ ↦ eA (x (eG.symm g₂)), (hX x).mp hx, rfl⟩⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨fun u₁ ↦ eA.symm
            (w ⟨eG u₁.val, Finset.mem_map_of_mem _ u₁.property⟩), by
            rcases mem_admissibleBlocks_iff.mp hw with ⟨y, hy, rfl⟩
            refine ⟨fun g₁ ↦ eA.symm (y (eG g₁)), (hX _).mpr ?_, rfl⟩
            have hy' : (fun g₂ ↦ eA (eA.symm (y (eG (eG.symm g₂))))) = y := funext fun _ ↦ by simp
            rwa [hy']⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| funext fun _ ↦ by simp
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext <| funext fun u₂ ↦ by
          simp only [Equiv.apply_symm_apply]
          exact congrArg w (Subtype.ext (MulEquiv.apply_symm_apply eG u₂.val)) }
  rw [MulSubshift.topEntropy_def, MulSubshift.topEntropy_def]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨F₁, hF₁, rfl⟩
    exact ⟨F₁.map eG.toEmbedding, hF₁.map, by rw [Finset.card_map, hcard F₁]⟩
  · rintro ⟨F₂, hF₂, rfl⟩
    let F₁ : Finset G₁ := F₂.map eG.symm.toEmbedding
    have hmap : F₁.map eG.toEmbedding = F₂ := by ext g₂; simp [F₁]
    exact ⟨F₁, hF₂.map, by rw [hcard F₁, hmap, Finset.card_map]⟩

end TopEntropyInvariance

section TopEntropyGroup
variable {A G : Type*} [TopologicalSpace A] [Finite A] [Group G]

/-- **Combinatorial Shearer inequality for subshifts**: for any subshift `X` over a finite alphabet
and group `G`, and any nonempty finite sets `E, F : Finset G`,
`log |L_F(X)| / |F| ≤ (|F * E⁻¹| / |F|) * (log |L_E(X)| / |E|)`. -/
theorem log_card_admissibleBlocks_div_le [DecidableEq G] (X : MulSubshift A G) {E F : Finset G}
    (hE : E.Nonempty) (hF : F.Nonempty) :
    Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) F)) / (F.card : ℝ) ≤
      ((F * E⁻¹).card : ℝ) / (F.card : ℝ) *
        (Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) E)) / (E.card : ℝ)) := by
  by_cases hX : (X : Set (G → A)).Nonempty
  · set B : Set (F → A) := admissibleBlocks (X : Set (G → A)) F
    set BE : Set (E → A) := admissibleBlocks (X : Set (G → A)) E
    have hB_fin : B.Finite := Set.toFinite B
    have hBE_fin : BE.Finite := Set.toFinite BE
    have hB_pos : (0 : ℝ) < B.ncard :=
      Nat.cast_pos.mpr ((Set.ncard_pos hB_fin).mpr (admissibleBlocks_nonempty_iff.mpr hX))
    let S : Finset G := F * E⁻¹
    let T : G → Finset F := fun g ↦ Finset.univ.filter fun x : F ↦ g⁻¹ * x.val ∈ E
    have hE_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hE.card_pos
    have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hF.card_pos
    have hcov : ∀ x : F, (E.card : ℝ) ≤ ∑ g ∈ S with x ∈ T g, (1 : ℝ) := fun x ↦ by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hfilt : S.filter (fun g ↦ x ∈ T g) = S.filter (fun g ↦ g⁻¹ * x.val ∈ E) := by
        ext g; simp [T]
      rw [hfilt, card_filter_inv_mul_mem E F x]
    have hsh := InformationTheory.ncard_rpow_le_prod_ncard_image_restrict_rpow hB_fin S T
      (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hE_pos hcov
    have hfactor : ∀ g : G, (((T g).restrict '' B).ncard : ℝ) ≤ (BE.ncard : ℝ) := fun g ↦ by
      let ψ : (E → A) → (T g → A) :=
          fun w y ↦ w ⟨g⁻¹ * y.val.val, (Finset.mem_filter.mp y.property).2⟩
      have hsub : (T g).restrict '' B ⊆ ψ '' BE := by
        rintro _ ⟨w, hw, rfl⟩; rcases mem_admissibleBlocks_iff.mp hw with ⟨x, hx, rfl⟩
        exact ⟨fun e : E ↦ x (g * e.val), ⟨mulShift g x, X.mapsTo g hx, rfl⟩,
          funext fun y ↦ by simp [ψ, Finset.restrict]⟩
      exact_mod_cast (Set.ncard_le_ncard hsub (hBE_fin.image ψ)).trans (Set.ncard_image_le hBE_fin)
    have hprod_le : ∀ T₀ : Finset G,
        ∏ g ∈ T₀, (((T g).restrict '' B).ncard : ℝ) ≤ ∏ _g ∈ T₀, (BE.ncard : ℝ) := fun T₀ ↦ by
      induction T₀ using Finset.induction_on with
      | empty => simp
      | @insert g s hg ih =>
        rw [Finset.prod_insert hg, Finset.prod_insert hg]
        exact mul_le_mul (hfactor g) ih (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
          (Nat.cast_nonneg _)
    have hprod : (B.ncard : ℝ) ^ (E.card : ℝ) ≤ (BE.ncard : ℝ) ^ S.card := by
      refine hsh.trans ?_
      simp_rw [Real.rpow_one]
      exact (hprod_le S).trans_eq (Finset.prod_const _)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hB_pos _) hprod
    rw [Real.log_rpow hB_pos, Real.log_pow] at hlog
    rw [Nat.card_coe_set_eq B, Nat.card_coe_set_eq BE]
    calc Real.log (B.ncard : ℝ) / (F.card : ℝ)
        = (E.card : ℝ) * Real.log (B.ncard : ℝ) / ((E.card : ℝ) * (F.card : ℝ)) := by
          field_simp [hE_pos.ne', hF_pos.ne']
      _ ≤ (S.card : ℝ) * Real.log (BE.ncard : ℝ) / ((E.card : ℝ) * (F.card : ℝ)) :=
          div_le_div_of_nonneg_right hlog (mul_pos hE_pos hF_pos).le
      _ = (S.card : ℝ) / (F.card : ℝ) * (Real.log (BE.ncard : ℝ) / (E.card : ℝ)) := by ring
  · simp [Set.not_nonempty_iff_eq_empty.mp hX]

/-- On a finite group `G` and finite alphabet `A`, every subshift satisfies
`X.topEntropy = Real.log (Nat.card X) / (Nat.card G)`. -/
theorem MulSubshift.topEntropy_of_finite [Finite G] (X : MulSubshift A G) :
    X.topEntropy = Real.log (Nat.card X) / (Nat.card G : ℝ) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hcard_univ : Nat.card (admissibleBlocks (X : Set (G → A)) Finset.univ) = Nat.card X :=
    Nat.card_congr
      { toFun := fun ⟨w, hw⟩ ↦ ⟨fun g ↦ w ⟨g, Finset.mem_univ g⟩, by
          rcases mem_admissibleBlocks_iff.mp hw with ⟨x, hx, rfl⟩; exact hx⟩
        invFun := fun x ↦ ⟨fun u ↦ x.val u.val, ⟨x.val, x.property, rfl⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hGcard : ((Finset.univ : Finset G).card : ℝ) = (Nat.card G : ℝ) := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  refine le_antisymm ?_ ((MulSubshift.le_topEntropy_iff X).mpr fun E hE ↦ ?_)
  · have h := X.topEntropy_le_div (Finset.univ_nonempty : (Finset.univ : Finset G).Nonempty)
    rwa [hcard_univ, hGcard] at h
  · have hsh := log_card_admissibleBlocks_div_le X hE
      (Finset.univ_nonempty : (Finset.univ : Finset G).Nonempty)
    have hGpos : (0 : ℝ) < (Finset.univ : Finset G).card :=
      Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
    rwa [univ_mul_inv_eq_univ hE, div_self hGpos.ne', one_mul, hcard_univ, hGcard] at hsh

/-- Along any right Følner sequence `F`, the normalized log block counts converge to
`X.topEntropy`. -/
theorem MulSubshift.tendsto_topEntropy_of_isRightFoelnerSeq (X : MulSubshift A G)
    {F : ℕ → Finset G} (hF : IsRightFoelnerSeq F) :
    Tendsto
      (fun n ↦ Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) (F n))) / ((F n).card : ℝ))
      atTop (𝓝 X.topEntropy) :=
  tendsto_div_card_sInf_of_isRightFoelnerSeq
    (φ := fun E ↦ Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) E)))
    (fun _ _ ↦ log_natCard_nonneg _)
    (fun {_} _ _ hE hF' ↦ log_card_admissibleBlocks_div_le X hE hF') hF

/-- Along any right Følner sequence `F`, `X.topEntropy` equals the infimum of the normalized log
block counts along `F`. -/
theorem MulSubshift.topEntropy_eq_iInf_of_isRightFoelnerSeq (X : MulSubshift A G)
    {F : ℕ → Finset G} (hF : IsRightFoelnerSeq F) :
    X.topEntropy =
      ⨅ n : ℕ, Real.log (Nat.card (admissibleBlocks (X : Set (G → A)) (F n))) / ((F n).card : ℝ) :=
  sInf_eq_iInf_of_tendsto_ge (fun n ↦ X.topEntropy_le_div (hF.nonempty n))
    (X.tendsto_topEntropy_of_isRightFoelnerSeq hF)

end TopEntropyGroup

/-! ### 4. Entropy minimality and the SFT entropy spectrum -/

section EntropyMinimal
variable {A G : Type*} [TopologicalSpace A] [Monoid G]

/-- A subshift `X` is **entropy minimal** if every nonempty proper subshift `Y < X` satisfies
`Y.topEntropy < X.topEntropy`. -/
def MulSubshift.IsEntropyMinimal (X : MulSubshift A G) : Prop :=
  ∀ Y : MulSubshift A G, (Y : Set (G → A)).Nonempty → Y < X → Y.topEntropy < X.topEntropy

theorem MulSubshift.isEntropyMinimal_def (X : MulSubshift A G) :
    X.IsEntropyMinimal =
      (∀ Y : MulSubshift A G, (Y : Set (G → A)).Nonempty → Y < X → Y.topEntropy < X.topEntropy) :=
  rfl

@[simp, grind =]
theorem MulSubshift.isEntropyMinimal_iff {X : MulSubshift A G} :
    X.IsEntropyMinimal ↔
      ∀ Y : MulSubshift A G, (Y : Set (G → A)).Nonempty → Y < X → Y.topEntropy < X.topEntropy :=
  Iff.rfl

/-- Over a finite alphabet `A`, the full shift `⊤` is entropy minimal. -/
theorem MulSubshift.isEntropyMinimal_top [Finite A] :
    (⊤ : MulSubshift A G).IsEntropyMinimal := by
  classical
  intro Y hYne hYlt
  obtain ⟨x, hxY⟩ : ∃ x : G → A, x ∉ (Y : Set (G → A)) := by
    by_contra h; push Not at h
    exact hYlt.ne (MulSubshift.coe_eq_univ.mp (Set.eq_univ_iff_forall.mpr h))
  obtain ⟨U, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem Y.isClosed hxY
  let E : Finset G := insert 1 U
  have hEne : E.Nonempty := Finset.insert_nonempty 1 U
  let w₀ : E → A := fun u ↦ x u.val
  have hw₀ : w₀ ∉ admissibleBlocks (Y : Set (G → A)) E := by
    rintro ⟨y, hyY, hyw⟩
    exact Set.disjoint_left.mp hdisj
      (fun i hi ↦ by simpa [w₀] using congrFun hyw ⟨i, Finset.mem_insert_of_mem hi⟩) hyY
  have _ : Nonempty (admissibleBlocks (Y : Set (G → A)) E) :=
    (admissibleBlocks_nonempty_iff.mpr hYne).to_subtype
  have hB_lt : Nat.card (admissibleBlocks (Y : Set (G → A)) E) < Nat.card (E → A) := by
    rw [Nat.card_coe_set_eq]
    have hss : admissibleBlocks (Y : Set (G → A)) E ⊂ Set.univ :=
      Set.ssubset_univ_iff.mpr fun h ↦ hw₀ (by rw [h]; exact Set.mem_univ w₀)
    have hlt := Set.ncard_lt_ncard hss (Set.toFinite Set.univ)
    rwa [Set.ncard_univ] at hlt
  have hcard_fun : Nat.card (E → A) = (Nat.card A) ^ E.card := by
    have hEcard : Nat.card E = E.card := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_coe E
    rw [Nat.card_fun, hEcard]
  have hEpos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hEne.card_pos
  calc Y.topEntropy
      ≤ Real.log (Nat.card (admissibleBlocks (Y : Set (G → A)) E)) / (E.card : ℝ) :=
        Y.topEntropy_le_div hEne
    _ < Real.log ((Nat.card A : ℝ) ^ E.card) / (E.card : ℝ) := by
        refine div_lt_div_of_pos_right ?_ hEpos
        rw [← Nat.cast_pow, ← hcard_fun]
        exact Real.log_lt_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_lt.mpr hB_lt)
    _ = (⊤ : MulSubshift A G).topEntropy := by
        rw [Real.log_pow, mul_div_cancel_left₀ _ hEpos.ne', MulSubshift.topEntropy_top]

end EntropyMinimal

section SFTEntropyMinimal
variable {A G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Inhabited A]
  [Monoid G] [IsLeftCancelMul G]

/-- A subshift `X` is **SFT-entropy minimal** if every nonempty proper subshift of finite type
`Y < X` satisfies `Y.topEntropy < X.topEntropy`. -/
def MulSubshift.IsSFTEntropyMinimal (X : MulSubshift A G) : Prop :=
  ∀ Y : MulSubshift A G, Y.IsOfFiniteType → (Y : Set (G → A)).Nonempty → Y < X →
    Y.topEntropy < X.topEntropy

theorem MulSubshift.isSFTEntropyMinimal_def (X : MulSubshift A G) :
    X.IsSFTEntropyMinimal = (∀ Y : MulSubshift A G, Y.IsOfFiniteType →
      (Y : Set (G → A)).Nonempty → Y < X → Y.topEntropy < X.topEntropy) := rfl

@[simp, grind =]
theorem MulSubshift.isSFTEntropyMinimal_iff {X : MulSubshift A G} :
    X.IsSFTEntropyMinimal ↔ ∀ Y : MulSubshift A G, Y.IsOfFiniteType →
      (Y : Set (G → A)).Nonempty → Y < X → Y.topEntropy < X.topEntropy := Iff.rfl

/-- Over a finite discrete alphabet, a subshift of finite type is entropy minimal iff it is
SFT-entropy minimal. -/
theorem MulSubshift.isEntropyMinimal_iff_isSFTEntropyMinimal [Finite A] {X : MulSubshift A G}
    (hX : X.IsOfFiniteType) : X.IsEntropyMinimal ↔ X.IsSFTEntropyMinimal := by
  refine ⟨fun h Y _ hYne hYlt ↦ h Y hYne hYlt, fun h Y hYne hYlt ↦ ?_⟩
  obtain ⟨x, hxX, hxY⟩ : ∃ x : G → A, x ∈ X ∧ x ∉ Y := by
    by_contra hall; push Not at hall; exact hYlt.ne (le_antisymm hYlt.le hall)
  obtain ⟨U, hdisj⟩ := exists_cylinder_disjoint_of_isClosed_of_notMem Y.isClosed hxY
  let p : Pattern A G := Pattern.fromConfig x U
  let Z : MulSubshift A G := X ⊓ MulSubshift.ofForbidden {p}
  have hYZ : Y ≤ Z := le_inf hYlt.le fun y hyY ↦ by
    rw [MulSubshift.mem_ofForbidden_iff]; rintro q hq g hoc
    rw [Set.mem_singleton_iff.mp hq] at hoc
    have hshift_cyl : mulShift g y ∈ cylinder U x := fun i hi ↦ by
      have := Pattern.mulOccursInAt_iff.mp hoc i (by rwa [Pattern.fromConfig_support])
      rwa [Pattern.fromConfig_config_of_mem x U hi] at this
    exact Set.disjoint_left.mp hdisj hshift_cyl (Y.mapsTo g hyY)
  have hZlt : Z < X := lt_of_le_of_ne inf_le_left fun heq ↦
    MulSubshift.mem_ofForbidden_iff.mp (MulSubshift.mem_inf.mp (heq ▸ hxX)).2 p rfl 1
      (Pattern.mulOccursInAt_one_fromConfig x U)
  exact (MulSubshift.topEntropy_mono hYZ).trans_lt
    (h Z (hX.inf ⟨{p}, by simp⟩) (hYne.mono hYZ) hZlt)

end SFTEntropyMinimal

section SFTSpectrum

private def mapPattern {A₁ A₂ G₁ G₂ : Type*} [Inhabited A₁] [Inhabited A₂] [Monoid G₁] [Monoid G₂]
    (eG : G₁ ≃* G₂) (eA : A₁ ≃ A₂) (p : Pattern A₁ G₁) : Pattern A₂ G₂ where
  config g₂ := by
    classical
    exact if g₂ ∈ p.support.map eG.toEmbedding then eA (p.config (eG.symm g₂)) else default
  support := p.support.map eG.toEmbedding
  condition g₂ hg₂ := by classical exact ite_eq_right hg₂

private lemma mapPattern_mulOccursInAt_iff {A₁ A₂ G₁ G₂ : Type*} [Inhabited A₁] [Inhabited A₂]
    [Monoid G₁] [Monoid G₂] (eG : G₁ ≃* G₂) (eA : A₁ ≃ A₂) (p : Pattern A₁ G₁)
    (x : G₁ → A₁) (g₁ : G₁) :
    (mapPattern eG eA p).mulOccursInAt (fun g₂ ↦ eA (x (eG.symm g₂))) (eG g₁) ↔
      p.mulOccursInAt x g₁ := by
  classical
  have hcfg : ∀ u ∈ p.support, (mapPattern eG eA p).config (eG u) = eA (p.config u) := fun u hu ↦ by
    simp [mapPattern, hu]
  rw [Pattern.mulOccursInAt_iff, Pattern.mulOccursInAt_iff]
  constructor
  · intro h u hu
    have h1 := h (eG u) (Finset.mem_map_of_mem _ hu)
    rw [hcfg u hu, ← map_mul, MulEquiv.symm_apply_apply] at h1
    exact eA.injective h1
  · intro h v hv
    rcases Finset.mem_map.mp hv with ⟨u, hu, rfl⟩
    change eA (x (eG.symm (eG g₁ * eG u))) = (mapPattern eG eA p).config (eG u)
    rw [hcfg u hu, ← map_mul, MulEquiv.symm_apply_apply]; exact congrArg eA (h u hu)

private lemma exists_sft_transport {A₁ A₂ G₁ G₂ : Type*}
    [TopologicalSpace A₁] [DiscreteTopology A₁] [Inhabited A₁]
    [TopologicalSpace A₂] [DiscreteTopology A₂] [Inhabited A₂]
    [Group G₁] [Group G₂] (eG : G₁ ≃* G₂) (eA : A₁ ≃ A₂)
    {X₁ : MulSubshift A₁ G₁} (hX₁ : X₁.IsOfFiniteType) (hne₁ : (X₁ : Set (G₁ → A₁)).Nonempty) :
    ∃ X₂ : MulSubshift A₂ G₂,
      X₂.IsOfFiniteType ∧ (X₂ : Set (G₂ → A₂)).Nonempty ∧ X₂.topEntropy = X₁.topEntropy := by
  classical
  rcases MulSubshift.isOfFiniteType_iff.mp hX₁ with ⟨F₁, rfl⟩
  let F₂ : Finset (Pattern A₂ G₂) := F₁.image (mapPattern eG eA)
  let X₂ : MulSubshift A₂ G₂ := MulSubshift.ofForbidden (↑F₂ : Set (Pattern A₂ G₂))
  have hmem : ∀ x : G₁ → A₁, x ∈ MulSubshift.ofForbidden (↑F₁ : Set (Pattern A₁ G₁)) ↔
      (fun g₂ ↦ eA (x (eG.symm g₂))) ∈ X₂ := fun x ↦ by
    simp only [X₂, F₂, MulSubshift.mem_ofForbidden_iff, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun hx p hp g₂ ↦ by
        simpa only [MulEquiv.apply_symm_apply] using
          (mapPattern_mulOccursInAt_iff eG eA p x (eG.symm g₂)).not.mpr (hx p hp (eG.symm g₂)),
      fun hx p hp g₁ ↦ (mapPattern_mulOccursInAt_iff eG eA p x g₁).not.mp (hx p hp (eG g₁))⟩
  obtain ⟨x₀, hx₀⟩ := hne₁
  exact ⟨X₂, ⟨F₂, rfl⟩, ⟨fun g₂ ↦ eA (x₀ (eG.symm g₂)), (hmem x₀).mp hx₀⟩,
    (MulSubshift.topEntropy_eq_of_mulEquiv_equiv eG eA hmem).symm⟩

universe u v

/-- The **SFT entropy spectrum** of a group `G`: the set of topological entropies attained by
nonempty subshifts of finite type on `G` over finite discrete alphabets. -/
def sftEntropySet (G : Type v) [Group G] : Set ℝ :=
  {r : ℝ | ∃ (A : Type) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
    (_ : Finite A) (_ : Inhabited A) (X : MulSubshift A G),
    X.IsOfFiniteType ∧ (X : Set (G → A)).Nonempty ∧ X.topEntropy = r}

theorem sftEntropySet_def (G : Type v) [Group G] :
    sftEntropySet G = {r : ℝ | ∃ (A : Type) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
      (_ : Finite A) (_ : Inhabited A) (X : MulSubshift A G),
      X.IsOfFiniteType ∧ (X : Set (G → A)).Nonempty ∧ X.topEntropy = r} := rfl

@[simp, grind =]
theorem mem_sftEntropySet_iff {G : Type v} [Group G] {r : ℝ} :
    r ∈ sftEntropySet G ↔ ∃ (A : Type) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
      (_ : Finite A) (_ : Inhabited A) (X : MulSubshift A G),
      X.IsOfFiniteType ∧ (X : Set (G → A)).Nonempty ∧ X.topEntropy = r := Iff.rfl

/-- Universe-invariance of `sftEntropySet`: allowing finite discrete alphabets in any universe `u`
yields the exact same set of SFT entropies. -/
theorem mem_sftEntropySet_iff_univ {G : Type v} [Group G] {r : ℝ} :
    r ∈ sftEntropySet G ↔ ∃ (A : Type u) (_ : TopologicalSpace A) (_ : DiscreteTopology A)
      (_ : Finite A) (_ : Inhabited A) (X : MulSubshift A G),
      X.IsOfFiniteType ∧ (X : Set (G → A)).Nonempty ∧ X.topEntropy = r := by
  constructor
  · rintro ⟨A, tA, dA, fA, iA, X, hXsft, hXne, rfl⟩
    let _ : TopologicalSpace (ULift.{u} A) := ⊥
    have _ : DiscreteTopology (ULift.{u} A) := ⟨rfl⟩
    have fA' : Finite (ULift.{u} A) := Equiv.ulift.finite_iff.mpr fA
    let _ : Inhabited (ULift.{u} A) := ⟨ULift.up default⟩
    obtain ⟨X', hX'sft, hX'ne, hX'ent⟩ :=
      exists_sft_transport (MulEquiv.refl G) Equiv.ulift.symm hXsft hXne
    exact ⟨ULift.{u} A, _, _, fA', _, X', hX'sft, hX'ne, hX'ent⟩
  · rintro ⟨A, tA, dA, fA, iA, X, hXsft, hXne, rfl⟩
    let _ : Fintype A := Fintype.ofFinite A
    let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
    let _ : TopologicalSpace (Fin (Fintype.card A)) := ⊥
    have _ : DiscreteTopology (Fin (Fintype.card A)) := ⟨rfl⟩
    let _ : Inhabited (Fin (Fintype.card A)) := ⟨eA default⟩
    obtain ⟨X', hX'sft, hX'ne, hX'ent⟩ := exists_sft_transport (MulEquiv.refl G) eA hXsft hXne
    exact ⟨Fin (Fintype.card A), _, _, inferInstance, _, X', hX'sft, hX'ne, hX'ent⟩

/-- Isomorphic groups have identical SFT entropy spectra. -/
theorem sftEntropySet_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    sftEntropySet G₁ = sftEntropySet G₂ := by
  ext r; constructor
  · rintro ⟨A, tA, dA, fA, iA, X, hXsft, hXne, rfl⟩
    obtain ⟨X', hX'sft, hX'ne, hX'ent⟩ := exists_sft_transport e (Equiv.refl A) hXsft hXne
    exact ⟨A, tA, dA, fA, iA, X', hX'sft, hX'ne, hX'ent⟩
  · rintro ⟨A, tA, dA, fA, iA, X, hXsft, hXne, rfl⟩
    obtain ⟨X', hX'sft, hX'ne, hX'ent⟩ := exists_sft_transport e.symm (Equiv.refl A) hXsft hXne
    exact ⟨A, tA, dA, fA, iA, X', hX'sft, hX'ne, hX'ent⟩

end SFTSpectrum

/-! ### 5. Non-vacuity and separation witnesses on `[Nontrivial]` carriers -/

section Witnesses

/-- Positive witness for `IsRightFoelnerSeq` on `Multiplicative ℤ`. -/
theorem exists_isRightFoelnerSeq_multiplicative_int :
    ∃ F : ℕ → Finset (Multiplicative ℤ), IsRightFoelnerSeq F := by
  have _ : Countable (Multiplicative ℤ) := Multiplicative.toAdd.countable_iff.mpr inferInstance
  exact hasFoelnerSets_iff_exists_isRightFoelnerSeq.mp TauCeti.hasFoelnerSets_multiplicative_int

/-- Negative witness for `IsRightFoelnerSeq` on `Multiplicative ℤ`: `fun _ ↦ {1}` is not a right
Følner sequence. -/
theorem exists_not_isRightFoelnerSeq_multiplicative_int :
    ∃ F : ℕ → Finset (Multiplicative ℤ), (∀ n, (F n).Nonempty) ∧ ¬ IsRightFoelnerSeq F := by
  refine ⟨fun _ ↦ {1}, fun _ ↦ Finset.singleton_nonempty 1, fun hF ↦ ?_⟩
  have hdiv : Tendsto (fun _ : ℕ ↦ (({1} : Finset (Multiplicative ℤ)).card : ℕ)) atTop atTop :=
    hF.tendsto_card_atTop_of_infinite
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hdiv 2
  have hle := hN N le_rfl; simp at hle

/-- The full binary shift on `Multiplicative ℤ` has topological entropy `Real.log 2`. -/
theorem topEntropy_top_bool_multiplicative_int :
    (⊤ : MulSubshift Bool (Multiplicative ℤ)).topEntropy = Real.log 2 := by
  simp [Nat.card_eq_fintype_card]

/-- The full binary shift on `Multiplicative (ZMod 2)` has topological entropy `Real.log 2`. -/
theorem topEntropy_top_bool_multiplicative_zmod_two :
    (⊤ : MulSubshift Bool (Multiplicative (ZMod 2))).topEntropy = Real.log 2 := by
  simp [Nat.card_eq_fintype_card]

/-- Positive witness for `IsEntropyMinimal` on `Bool` and `Multiplicative ℤ`. -/
theorem exists_isEntropyMinimal_bool_multiplicative_int :
    ∃ X : MulSubshift Bool (Multiplicative ℤ), 0 < X.topEntropy ∧ X.IsEntropyMinimal :=
  ⟨⊤, by rw [topEntropy_top_bool_multiplicative_int]; exact Real.log_pos one_lt_two,
    MulSubshift.isEntropyMinimal_top⟩

/-- Negative witness for `IsEntropyMinimal` on `Bool` and `Multiplicative ℤ`: the two-constant
subshift `{const false, const true}` is nonempty and not entropy minimal. -/
theorem exists_not_isEntropyMinimal_bool_multiplicative_int :
    ∃ X : MulSubshift Bool (Multiplicative ℤ),
      (X : Set (Multiplicative ℤ → Bool)).Nonempty ∧ ¬ X.IsEntropyMinimal := by
  let c₀ : Multiplicative ℤ → Bool := fun _ ↦ false
  let c₁ : Multiplicative ℤ → Bool := fun _ ↦ true
  let X : MulSubshift Bool (Multiplicative ℤ) :=
    { carrier := {c₀, c₁}, isClosed := isClosed_singleton.union isClosed_singleton
      mapsTo := fun _ _ hx ↦ by rcases hx with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl] }
  let Y : MulSubshift Bool (Multiplicative ℤ) :=
    { carrier := {c₀}, isClosed := isClosed_singleton
      mapsTo := fun _ _ hx ↦ by rcases hx with rfl; exact rfl }
  have hXent : X.topEntropy = 0 :=
    X.topEntropy_eq_zero_of_finite_of_infinite (Set.toFinite ({c₀, c₁} : Set _))
  have hYent : Y.topEntropy = 0 := Y.topEntropy_singleton_eq_zero rfl
  have hYlt : Y < X := lt_of_le_of_ne (fun _ hx ↦ Or.inl hx) fun heq ↦ by
    have hval := congrFun (Set.mem_singleton_iff.mp (show c₁ ∈ Y from heq ▸ Or.inr rfl)) 1
    simp [c₀, c₁] at hval
  refine ⟨X, ⟨c₀, Or.inl rfl⟩, fun hmin ↦ ?_⟩
  linarith [hmin Y ⟨c₀, rfl⟩ hYlt]

/-- `Real.log 2` belongs to `sftEntropySet (Multiplicative ℤ)`, whereas `-1` does not. -/
theorem log_two_mem_and_neg_one_notMem_sftEntropySet_multiplicative_int :
    Real.log 2 ∈ sftEntropySet (Multiplicative ℤ) ∧
      (-1 : ℝ) ∉ sftEntropySet (Multiplicative ℤ) := by
  refine ⟨⟨Bool, inferInstance, inferInstance, inferInstance, inferInstance, ⊤,
    MulSubshift.isOfFiniteType_top, ⟨fun _ ↦ false, trivial⟩,
    topEntropy_top_bool_multiplicative_int⟩, ?_⟩
  rintro ⟨_, _, _, _, _, X, _, _, hX⟩
  linarith [X.topEntropy_nonneg]

end Witnesses

end SymbolicDynamics.FullShift
