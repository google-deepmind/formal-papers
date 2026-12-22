module

public import PaperLib.Analysis.BooleanFunction.DirectedIsoperimetry
public import PaperLib.Analysis.BooleanFunction.Hypercontractivity

import Mathlib.Analysis.MeanInequalities

/-!
# Subcube Restrictions, One-Sided Sensitivity, and One-Sided Undirected Talagrand Inequality

Subcube merge embeddings across $J \subseteq \iota$ and $J^c$, one-sided ($1 \to 0$) sensitive
coordinate sets and pointwise sensitivity, level-one Walsh–Fourier weight bounds under subcube
restrictions, finite Bernoulli($p$) subset expectations, and the one-sided undirected Talagrand
sensitivity inequality under standard Lean axioms.

## Main declarations

- `BooleanFunction.oneSidedSensitiveCoords`, `BooleanFunction.oneSidedSensitivity`: one-sided
  ($1 \to 0$) sensitive coordinate set and pointwise sensitivity of a Boolean function.
- `BooleanFunction.subcubeMerge`, `BooleanFunction.cubeExpect_subcubeMerge`,
  `BooleanFunction.subcubeMerge_flipCoord_left`: subcube restriction merge map, Fubini expectation
  identity, and coordinate-flip compatibility.
- `BooleanFunction.one_eighth_boolVar_le_cubeExpect_sqrt_oneSidedSensitivity`: one-sided undirected
  Talagrand inequality $\frac{1}{8}\,\mathrm{Var}_{0, 1}(f) \le
  \mathbb{E}_x[\sqrt{\mathrm{sens}^{1 \to 0}_f(x)}]$.
-/

public section
noncomputable section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true boolSign_eq_one_or_neg_one)
local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### One-Sided Sensitive Coordinates and Level-One Spectral Bound -/

section LevelOneBound

/-- One-sided ($1 \to 0$) sensitive coordinate set
$S^{1 \to 0}_f(x) := \{i \in \iota : f(x) = \mathrm{true} \text{ and }
f(x^{\oplus i}) = \mathrm{false}\}$ of $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$. -/
@[expose]
def oneSidedSensitiveCoords {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) (x : ι → Bool) :
    Finset ι :=
  by classical exact Finset.univ.filter (fun i ↦ f x = true ∧ f (flipCoord i x) = false)

/-- Definitional unfolding of `BooleanFunction.oneSidedSensitiveCoords`. -/
lemma oneSidedSensitiveCoords_def {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool)
    (x : ι → Bool) :
    oneSidedSensitiveCoords f x =
      (by classical exact
        Finset.univ.filter (fun i ↦ f x = true ∧ f (flipCoord i x) = false)) := rfl

private lemma flipCoord_congr_dec_oss {ι : Type*} [DecidableEq ι] (i : ι) (x : Ω[ι]) :
    (@flipCoord ι (Classical.decEq ι) i x) = flipCoord i x := by convert rfl

/-- Membership characterization for `BooleanFunction.oneSidedSensitiveCoords`. -/
@[simp]
lemma mem_oneSidedSensitiveCoords_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {x : ι → Bool} {i : ι} :
    i ∈ oneSidedSensitiveCoords f x ↔ f x = true ∧ f (flipCoord i x) = false := by
  rw [oneSidedSensitiveCoords_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipCoord_congr_dec_oss]

/-- Pointwise one-sided ($1 \to 0$) sensitivity
$\mathrm{sens}^{1 \to 0}_f(x) := |S^{1 \to 0}_f(x)|$. -/
@[expose]
def oneSidedSensitivity {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) (x : ι → Bool) : ℕ :=
  (oneSidedSensitiveCoords f x).card

/-- Definitional unfolding of `BooleanFunction.oneSidedSensitivity`. -/
lemma oneSidedSensitivity_def {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) (x : ι → Bool) :
    oneSidedSensitivity f x = (oneSidedSensitiveCoords f x).card := rfl

private lemma fourierWeight_one_eq_sum_singleton {ι : Type*} [Fintype ι] (h : Ω[ι] → ℝ) :
    fourierWeight 1 h = ∑ i : ι, fourierCoeff h {i} ^ 2 := by
  rw [fourierWeight_def, Finset.powersetCard_one, Finset.sum_map]
  rfl

private lemma abs_fourierCoeff_singleton_le_coordInf {ι : Type*} [Fintype ι]
    {h : Ω[ι] → ℝ} (hh : IsBoolValued h) (i : ι) :
    |fourierCoeff h {i}| ≤ coordInf i h := by
  classical
  have hfc : fourierCoeff h {i} = cubeExpect (coordDiff i h) := by
    rw [fourierCoeff_def, cubeInner_def, cubeExpect_split_coord i]
    refine congr_arg cubeExpect (funext fun x ↦ ?_)
    have hu : ∀ b : Bool, (@Function.update ι (fun _ ↦ Bool) (Classical.decEq ι) x i b) =
        Function.update x i b := fun _ ↦ by convert rfl
    rw [hu false, hu true, walshChar_singleton, walshChar_singleton, Function.update_self,
      Function.update_self, boolSign_false, boolSign_true, coordDiff_apply]
    ring
  rw [hfc, ← hh.cubeExpect_abs_coordDiff_rpow zero_lt_one i]
  simpa only [Real.rpow_one] using abs_cubeExpect_le (coordDiff i h)

private lemma boolCoordInf_eq_two_mul_cubeExpect_oneSided {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (g : Ω[ι] → Bool) :
    boolCoordInf i g =
      2 * cubeExpect (fun x ↦ if i ∈ oneSidedSensitiveCoords g x then (1 : ℝ) else 0) := by
  let R : Ω[ι] → ℝ := fun x ↦ if i ∈ oneSidedSensitiveCoords g x then 1 else 0
  have h2 : 2 * cubeExpect R = cubeExpect (fun x ↦ R x + R (flipCoord i x)) := by
    rw [cubeExpect_add, cubeExpect_flipCoord]; ring
  rw [h2, boolCoordInf_eq_cubeExpect_ne]
  refine congr_arg cubeExpect (funext fun x ↦ ?_)
  dsimp [R]
  simp only [mem_oneSidedSensitiveCoords_iff, flipCoord_flipCoord]
  cases g x <;> cases g (flipCoord i x) <;> norm_num

private lemma fourierWeight_one_le_two_mul_cubeExpect_sqrt_oneSided {ι : Type*} [Fintype ι]
    (g : Ω[ι] → Bool) :
    fourierWeight 1 (fun x ↦ σ (g x)) ≤
      2 * cubeExpect (fun x ↦ Real.sqrt (oneSidedSensitivity g x : ℝ)) := by
  classical
  let h : Ω[ι] → ℝ := fun x ↦ σ (g x)
  have hh : IsBoolValued h := isBoolValued_iff.mpr fun x ↦ boolSign_eq_one_or_neg_one (g x)
  let W1 : ℝ := fourierWeight 1 h
  have hW1_nn : 0 ≤ W1 := fourierWeight_nonneg 1 h
  have hW1_le1 : W1 ≤ 1 := by
    have hvar : W1 ≤ cubeVar h := by
      rw [cubeVar_eq_sum_fourierWeight]
      by_cases hne : 1 ≤ Fintype.card ι
      · exact Finset.single_le_sum (fun k _ ↦ fourierWeight_nonneg k h)
          (Finset.mem_Icc.mpr ⟨le_rfl, hne⟩)
      · have h0 : W1 = 0 := fourierWeight_eq_zero_of_card_lt (by omega) h
        rw [h0]; exact Finset.sum_nonneg fun k _ ↦ fourierWeight_nonneg k h
    exact hvar.trans hh.cubeVar_le_one
  let R : ι → Ω[ι] → ℝ := fun i x ↦ if i ∈ oneSidedSensitiveCoords g x then 1 else 0
  have hstep1 : W1 ≤ 2 * cubeExpect (fun x ↦ ∑ i : ι, |fourierCoeff h {i}| * R i x) := by
    have hsum : W1 ≤ ∑ i : ι, |fourierCoeff h {i}| * (2 * cubeExpect (R i)) := by
      rw [show W1 = ∑ i : ι, fourierCoeff h {i} ^ 2 from fourierWeight_one_eq_sum_singleton h]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← sq_abs]
      have hle := (abs_fourierCoeff_singleton_le_coordInf hh i).trans_eq
        ((boolCoordInf_def i g).symm.trans (boolCoordInf_eq_two_mul_cubeExpect_oneSided i g))
      simpa only [sq] using mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    refine hsum.trans_eq ?_
    have hterm : ∀ i : ι, |fourierCoeff h {i}| * (2 * cubeExpect (R i)) =
        2 * cubeExpect (fun x ↦ |fourierCoeff h {i}| * R i x) := fun i ↦ by
      rw [cubeExpect_smul]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← cubeExpect_sum]
  have hpt : ∀ x : Ω[ι], (∑ i : ι, |fourierCoeff h {i}| * R i x) ≤
      Real.sqrt W1 * Real.sqrt (oneSidedSensitivity g x : ℝ) := fun x ↦ by
    refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i ↦ |fourierCoeff h {i}|) (fun i ↦ R i x)).trans_eq ?_
    congr 1
    · simp_rw [sq_abs]
      rw [← fourierWeight_one_eq_sum_singleton h]
    · congr 1
      have hsq : ∀ i : ι, R i x ^ 2 = R i x := fun i ↦ by dsimp [R]; split_ifs <;> norm_num
      simp_rw [hsq]
      dsimp [R]
      rw [oneSidedSensitivity_def, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hquad : W1 ≤ 2 * Real.sqrt W1 *
      cubeExpect (fun x ↦ Real.sqrt (oneSidedSensitivity g x : ℝ)) := by
    calc W1 ≤ 2 * cubeExpect (fun x ↦ ∑ i : ι, |fourierCoeff h {i}| * R i x) := hstep1
      _ ≤ 2 * cubeExpect (fun x ↦ Real.sqrt W1 * Real.sqrt (oneSidedSensitivity g x : ℝ)) :=
          mul_le_mul_of_nonneg_left (cubeExpect_mono hpt) zero_le_two
      _ = 2 * Real.sqrt W1 * cubeExpect (fun x ↦ Real.sqrt (oneSidedSensitivity g x : ℝ)) := by
          rw [cubeExpect_smul, mul_assoc]
  rcases eq_or_lt_of_le hW1_nn with h0 | hpos
  · change W1 ≤ _
    rw [← h0]
    exact mul_nonneg zero_le_two (cubeExpect_nonneg fun _ ↦ Real.sqrt_nonneg _)
  · have hsqrt_pos : 0 < Real.sqrt W1 := Real.sqrt_pos.mpr hpos
    have hsqrt_le1 : Real.sqrt W1 ≤ 1 :=
      (Real.sqrt_le_sqrt hW1_le1).trans_eq Real.sqrt_one
    have hW1_le_sqrt : W1 ≤ Real.sqrt W1 := by
      calc W1 = Real.sqrt W1 * Real.sqrt W1 := (Real.mul_self_sqrt hW1_nn).symm
        _ ≤ 1 * Real.sqrt W1 := mul_le_mul_of_nonneg_right hsqrt_le1 hsqrt_pos.le
        _ = Real.sqrt W1 := one_mul _
    have hdiv : Real.sqrt W1 ≤ 2 * cubeExpect (fun x ↦ Real.sqrt (oneSidedSensitivity g x : ℝ)) :=
      le_of_mul_le_mul_left
        (by
          calc Real.sqrt W1 * Real.sqrt W1 = W1 := Real.mul_self_sqrt hW1_nn
            _ ≤ Real.sqrt W1 *
                  (2 * cubeExpect (fun x ↦ Real.sqrt (oneSidedSensitivity g x : ℝ))) :=
              by linarith [hquad])
        hsqrt_pos
    exact hW1_le_sqrt.trans hdiv

end LevelOneBound

/-! ### Subcube Restriction Embeddings and Dyadic Random-Restriction Synthesis -/

section SubcubeAndRestrictions

/-- Subcube merge map combining a configuration $w : \↥J \to \mathrm{Bool}$ on $J \subseteq \iota$
and a configuration $u : \↥(J^c) \to \mathrm{Bool}$ on $J^c$ into a full configuration on $\iota$.
-/
@[expose]
def subcubeMerge {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι)
    (w : ↥J → Bool) (u : ↥(Jᶜ) → Bool) : ι → Bool :=
  fun i ↦ if hi : i ∈ J then w ⟨i, hi⟩ else u ⟨i, Finset.mem_compl.mpr hi⟩

/-- Definitional unfolding of `BooleanFunction.subcubeMerge`. -/
lemma subcubeMerge_def {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι)
    (w : ↥J → Bool) (u : ↥(Jᶜ) → Bool) :
    subcubeMerge J w u =
      fun i ↦ if hi : i ∈ J then w ⟨i, hi⟩ else u ⟨i, Finset.mem_compl.mpr hi⟩ := rfl

private def subcubeCoordEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset ι) :
    (↥(Jᶜ) ⊕ ↥J) ≃ ι where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if hi : i ∈ J then Sum.inr ⟨i, hi⟩ else Sum.inl ⟨i, Finset.mem_compl.mpr hi⟩
  left_inv q := by
    rcases q with ⟨j, hj⟩ | ⟨i, hi⟩
    · simp [Finset.mem_compl.mp hj]
    · simp [hi]
  right_inv i := by
    by_cases hi : i ∈ J <;> simp [hi]

/-- Fubini expectation splitting across `BooleanFunction.subcubeMerge` for $J \subseteq \iota$. -/
theorem cubeExpect_subcubeMerge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (F : (ι → Bool) → ℝ) :
    cubeExpect F =
      cubeExpect (fun u : ↥(Jᶜ) → Bool ↦
        cubeExpect (fun w : ↥J → Bool ↦ F (subcubeMerge J w u))) := by
  rw [← cubeExpect_comp_cubeCongr (subcubeCoordEquiv J) F, cubeExpect_sum_elim]
  refine congr_arg cubeExpect (funext fun u ↦ congr_arg cubeExpect (funext fun w ↦ congr_arg F ?_))
  ext i
  by_cases hi : i ∈ J <;> simp [subcubeCoordEquiv, subcubeMerge_def, hi]

/-- Flipping a coordinate $j \in \↥J$ in the left argument of `BooleanFunction.subcubeMerge`
agrees with flipping $j.1 \in \iota$ in the merged configuration. -/
theorem subcubeMerge_flipCoord_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (j : ↥J) (w : ↥J → Bool) (u : ↥(Jᶜ) → Bool) :
    subcubeMerge J (flipCoord j w) u = flipCoord j.val (subcubeMerge J w u) := by
  ext i
  by_cases hi : i ∈ J
  · by_cases hij : i = j.val
    · subst hij
      have hsub : (⟨j.val, hi⟩ : ↥J) = j := Subtype.ext rfl
      simp [subcubeMerge_def, hi, hsub]
    · have hsub : (⟨i, hi⟩ : ↥J) ≠ j := fun h ↦ hij (congr_arg Subtype.val h)
      simp [subcubeMerge_def, hi, flipCoord_of_ne w hsub, flipCoord_of_ne _ hij]
  · have hij : i ≠ j.val := fun h ↦ hi (h ▸ j.property)
    simp [subcubeMerge_def, hi, flipCoord_of_ne _ hij]

private lemma oneSidedSensitivity_subcubeMerge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (g : Ω[ι] → Bool) (w : Ω[↥J]) (u : Ω[↥(Jᶜ)]) :
    oneSidedSensitivity (fun w' ↦ g (subcubeMerge J w' u)) w =
      (oneSidedSensitiveCoords g (subcubeMerge J w u) ∩ J).card := by
  rw [oneSidedSensitivity_def]
  have hmap : (oneSidedSensitiveCoords (fun w' ↦ g (subcubeMerge J w' u)) w).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
      oneSidedSensitiveCoords g (subcubeMerge J w u) ∩ J := by
    ext i
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_inter,
      mem_oneSidedSensitiveCoords_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      rw [subcubeMerge_flipCoord_left] at hj
      exact ⟨hj, j.property⟩
    · rintro ⟨h1, hiJ⟩
      refine ⟨⟨i, hiJ⟩, ?_, rfl⟩
      rwa [subcubeMerge_flipCoord_left]
  rw [← hmap, Finset.card_map]

private def projFinset {ι : Type*} [DecidableEq ι] (K T : Finset ι) : Finset ↥K :=
  Finset.univ.filter (fun k : ↥K ↦ k.val ∈ T)

private lemma walshChar_subcubeMerge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J T : Finset ι) (w : Ω[↥J]) (u : Ω[↥(Jᶜ)]) :
    walshChar T (subcubeMerge J w u) =
      walshChar (projFinset J T) w * walshChar (projFinset (Jᶜ) T) u := by
  rw [walshChar_def, walshChar_def, walshChar_def]
  have hunion : T = (T ∩ J) ∪ (T ∩ Jᶜ) := by
    ext x; by_cases hx : x ∈ J <;> simp
  have hdisj : Disjoint (T ∩ J) (T ∩ Jᶜ) :=
    Disjoint.mono inf_le_right inf_le_right disjoint_compl_right
  conv_lhs => rw [hunion, Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_inter.mp hi).2⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hi).1⟩)
      (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun k hk ↦ ⟨k.val, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hk).2, k.property⟩,
          Subtype.ext rfl⟩)
      (fun i hi ↦ ?_)
    have hiJ : i ∈ J := (Finset.mem_inter.mp hi).2
    simp [subcubeMerge_def, hiJ]
  · refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_inter.mp hi).2⟩)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hi).1⟩)
      (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun k hk ↦ ⟨k.val, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hk).2, k.property⟩,
          Subtype.ext rfl⟩)
      (fun i hi ↦ ?_)
    have hiJc : i ∈ Jᶜ := (Finset.mem_inter.mp hi).2
    have hniJ : i ∉ J := Finset.mem_compl.mp hiJc
    simp [subcubeMerge_def, hniJ]

private lemma projFinset_eq_singleton_iff {ι : Type*} [DecidableEq ι]
    (J T : Finset ι) (j₀ : ↥J) :
    projFinset J T = {j₀} ↔ T ∩ J = {j₀.val} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext i
    simp only [Finset.mem_inter, Finset.mem_singleton]
    refine ⟨fun ⟨hiT, hiJ⟩ ↦ ?_, fun hi ↦ ?_⟩
    · have hm : (⟨i, hiJ⟩ : ↥J) ∈ projFinset J T :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩
      rw [h, Finset.mem_singleton] at hm
      exact congr_arg Subtype.val hm
    · subst hi
      have hm : j₀ ∈ projFinset J T := by rw [h]; exact Finset.mem_singleton_self j₀
      exact ⟨(Finset.mem_filter.mp hm).2, j₀.property⟩
  · ext k
    simp only [projFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hkT ↦ Subtype.ext ?_, fun hk ↦ ?_⟩
    · have hm : k.val ∈ T ∩ J := Finset.mem_inter.mpr ⟨hkT, k.property⟩
      rwa [h, Finset.mem_singleton] at hm
    · subst hk
      have hm : k.val ∈ T ∩ J := by rw [h]; exact Finset.mem_singleton_self k.val
      exact (Finset.mem_inter.mp hm).1

private lemma eq_of_inter_eq_and_projFinset_compl_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J T₁ T₂ : Finset ι} (hJ : T₁ ∩ J = T₂ ∩ J)
    (hJc : projFinset (Jᶜ) T₁ = projFinset (Jᶜ) T₂) : T₁ = T₂ := by
  ext i
  by_cases hi : i ∈ J
  · have h1 : i ∈ T₁ ∩ J ↔ i ∈ T₂ ∩ J := by rw [hJ]
    simpa [hi] using h1
  · have hic : i ∈ Jᶜ := Finset.mem_compl.mpr hi
    have h1 : (⟨i, hic⟩ : ↥(Jᶜ)) ∈ projFinset (Jᶜ) T₁ ↔
        (⟨i, hic⟩ : ↥(Jᶜ)) ∈ projFinset (Jᶜ) T₂ := by rw [hJc]
    simpa [projFinset] using h1

private lemma cubeExpect_fourierWeight_one_subcubeMerge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (h : Ω[ι] → ℝ) :
    cubeExpect (fun u : Ω[↥(Jᶜ)] ↦ fourierWeight 1 (fun w : Ω[↥J] ↦ h (subcubeMerge J w u))) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ (T ∩ J).card = 1), fourierCoeff h T ^ 2 := by
  simp_rw [fourierWeight_one_eq_sum_singleton]
  rw [cubeExpect_sum]
  have hsingle : ∀ j₀ : ↥J,
      cubeExpect (fun u : Ω[↥(Jᶜ)] ↦
        fourierCoeff (fun w : Ω[↥J] ↦ h (subcubeMerge J w u)) {j₀} ^ 2) =
      ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ T ∩ J = {j₀.val}), fourierCoeff h T ^ 2 := by
    intro j₀
    let ℱ : Finset (Finset ι) := Finset.univ.filter (fun T : Finset ι ↦ T ∩ J = {j₀.val})
    have hfc_u : ∀ u : Ω[↥(Jᶜ)],
        fourierCoeff (fun w : Ω[↥J] ↦ h (subcubeMerge J w u)) {j₀} =
          ∑ T ∈ ℱ, fourierCoeff h T * walshChar (projFinset (Jᶜ) T) u := fun u ↦ by
      have hexp : (fun w : Ω[↥J] ↦ h (subcubeMerge J w u)) =
          fun w ↦ ∑ T : Finset ι,
            (fourierCoeff h T * walshChar (projFinset (Jᶜ) T) u) *
              walshChar (projFinset J T) w := funext fun w ↦ by
        conv_lhs => rw [fourier_inversion h (subcubeMerge J w u)]
        exact Finset.sum_congr rfl fun T _ ↦ by rw [walshChar_subcubeMerge]; ring
      rw [hexp, fourierCoeff_sum]
      simp_rw [fourierCoeff_smul, fourierCoeff_walshChar, projFinset_eq_singleton_iff,
        mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
    simp_rw [hfc_u]
    have hsq_u : (fun u : Ω[↥(Jᶜ)] ↦
        (∑ T ∈ ℱ, fourierCoeff h T * walshChar (projFinset (Jᶜ) T) u) ^ 2) =
        fun u ↦ ∑ T₁ ∈ ℱ, ∑ T₂ ∈ ℱ,
          (fourierCoeff h T₁ * fourierCoeff h T₂) *
            (walshChar (projFinset (Jᶜ) T₁) u * walshChar (projFinset (Jᶜ) T₂) u) :=
      funext fun u ↦ by
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun T₁ _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun T₂ _ ↦ by ring
    rw [hsq_u, cubeExpect_sum]
    refine (Finset.sum_congr rfl fun T₁ hT₁ ↦ ?_).trans
      (Finset.sum_congr rfl fun T₁ _ ↦ (sq (fourierCoeff h T₁)).symm)
    rw [cubeExpect_sum]
    rw [Finset.sum_eq_single T₁]
    · rw [cubeExpect_smul, ← cubeInner_def, ← fourierCoeff_def, fourierCoeff_walshChar]
      simp
    · intro T₂ hT₂ hne
      rw [cubeExpect_smul, ← cubeInner_def, ← fourierCoeff_def, fourierCoeff_walshChar]
      have hne_proj : projFinset (Jᶜ) T₁ ≠ projFinset (Jᶜ) T₂ := fun heq ↦
        hne.symm (eq_of_inter_eq_and_projFinset_compl_eq (J := J)
          ((Finset.mem_filter.mp hT₁).2.trans (Finset.mem_filter.mp hT₂).2.symm) heq)
      simp [hne_proj]
    · intro hm; exact absurd hT₁ hm
  simp_rw [hsingle]
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext T
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      Finset.card_eq_one]
    refine ⟨fun ⟨j₀, hj₀⟩ ↦ ⟨j₀.val, hj₀⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    have hiJ : i ∈ J := by
      have hm : i ∈ T ∩ J := by rw [hi]; exact Finset.mem_singleton_self i
      exact (Finset.mem_inter.mp hm).2
    exact ⟨⟨i, hiJ⟩, hi⟩
  · intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T h1 h2
    have heq := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2
    exact hne (Subtype.ext (Finset.singleton_injective heq))

private def bernWeight {ι : Type*} [Fintype ι] (p : ℝ) (J : Finset ι) : ℝ :=
  p ^ J.card * (1 - p) ^ (Fintype.card ι - J.card)

private lemma bernWeight_nonneg {ι : Type*} [Fintype ι] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (J : Finset ι) : 0 ≤ bernWeight p J :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

private lemma sum_powerset_bernTerm {α : Type*} (U : Finset α) (p : ℝ) :
    (∑ B ∈ U.powerset, p ^ B.card * (1 - p) ^ (U.card - B.card)) = 1 := by
  have h1 : (p + (1 - p)) ^ U.card = 1 := by ring
  rw [add_pow] at h1
  conv_rhs => rw [← h1]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := Finset.card) (t := Finset.range (U.card + 1))
    (fun B hB ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card
      (Finset.mem_powerset.mp hB))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hflt : U.powerset.filter (fun B ↦ B.card = k) = U.powersetCard k := by
    ext B; simp [Finset.mem_powersetCard, Finset.mem_powerset]
  rw [hflt, Finset.sum_congr rfl (fun B hB ↦ by rw [(Finset.mem_powersetCard.mp hB).2]),
    Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  ring

private lemma sum_bernWeight_eq_one {ι : Type*} [Fintype ι] (p : ℝ) :
    (∑ J : Finset ι, bernWeight p J) = 1 := by
  simpa only [bernWeight, Finset.powerset_univ, Finset.card_univ] using
    sum_powerset_bernTerm (Finset.univ : Finset ι) p

private lemma sum_bernWeight_mem_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (i : ι) :
    (∑ J ∈ Finset.univ.filter (fun J : Finset ι ↦ i ∈ J), bernWeight p J) = p := by
  let U : Finset ι := Finset.univ.erase i
  have hcardU : U.card + 1 = Fintype.card ι := by
    dsimp [U]; rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    exact Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)
  have hbij : (∑ J ∈ Finset.univ.filter (fun J : Finset ι ↦ i ∈ J), bernWeight p J) =
      ∑ B ∈ U.powerset, p * (p ^ B.card * (1 - p) ^ (U.card - B.card)) := by
    refine (Finset.sum_bij (fun J _ ↦ J.erase i)
      (fun J _ ↦ Finset.mem_powerset.mpr fun x hx ↦ by
        rw [Finset.mem_erase] at hx
        exact Finset.mem_erase.mpr ⟨hx.1, Finset.mem_univ x⟩)
      (fun J₁ h₁ J₂ h₂ heq ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, heq])
      (fun B hB ↦ ⟨insert i B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_insert_self i B⟩,
        Finset.erase_insert (fun hiB ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hB hiB)).1
          rfl)⟩)
      (fun J hJ ↦ ?_))
    have hiJ : i ∈ J := (Finset.mem_filter.mp hJ).2
    have hcJ : (J.erase i).card + 1 = J.card := Finset.card_erase_add_one hiJ
    have hsub : Fintype.card ι - J.card = U.card - (J.erase i).card := by omega
    dsimp [bernWeight]
    rw [hsub, ← hcJ, pow_succ']
    ring
  rw [hbij, ← Finset.mul_sum, sum_powerset_bernTerm, mul_one]

private lemma sum_bernWeight_card_inter_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (T : Finset ι) :
    (∑ J ∈ Finset.univ.filter (fun J : Finset ι ↦ (T ∩ J).card = 1), bernWeight p J) =
      (T.card : ℝ) * p * (1 - p) ^ (T.card - 1) := by
  have hpart : Finset.univ.filter (fun J : Finset ι ↦ (T ∩ J).card = 1) =
      T.biUnion (fun t ↦ Finset.univ.filter (fun J : Finset ι ↦ T ∩ J = {t})) := by
    ext J
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_one,
      Finset.mem_biUnion]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, (Finset.mem_inter.mp (ht ▸ Finset.mem_singleton_self t)).1, ht⟩,
      fun ⟨t, _, ht⟩ ↦ ⟨t, ht⟩⟩
  rw [hpart, Finset.sum_biUnion]
  · have hterm : ∀ t ∈ T,
        (∑ J ∈ Finset.univ.filter (fun J : Finset ι ↦ T ∩ J = {t}), bernWeight p J) =
          p * (1 - p) ^ (T.card - 1) := fun t ht ↦ by
      have ht_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨t, ht⟩
      have hcard_compl : T.card + (Tᶜ).card = Fintype.card ι := Finset.card_add_card_compl T
      have hbij : (∑ J ∈ Finset.univ.filter (fun J : Finset ι ↦ T ∩ J = {t}), bernWeight p J) =
          ∑ B ∈ (Tᶜ).powerset,
            (p * (1 - p) ^ (T.card - 1)) * (p ^ B.card * (1 - p) ^ ((Tᶜ).card - B.card)) := by
        refine Finset.sum_bij (fun J _ ↦ J ∩ Tᶜ)
          (fun J _ ↦ Finset.mem_powerset.mpr Finset.inter_subset_right)
          (fun J₁ h₁ J₂ h₂ heq ↦ by
            have hu₁ : J₁ = (J₁ ∩ T) ∪ (J₁ ∩ Tᶜ) := by
              ext x; by_cases hx : x ∈ T <;> simp
            have hu₂ : J₂ = (J₂ ∩ T) ∪ (J₂ ∩ Tᶜ) := by
              ext x; by_cases hx : x ∈ T <;> simp
            rw [Finset.inter_comm J₁ T, (Finset.mem_filter.mp h₁).2] at hu₁
            rw [Finset.inter_comm J₂ T, (Finset.mem_filter.mp h₂).2, ← heq] at hu₂
            exact hu₁.trans hu₂.symm)
          (fun B hB ↦ ⟨insert t B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun ⟨hxT, hxtB⟩ ↦ hxtB.resolve_right fun hxB ↦
              Finset.mem_compl.mp (Finset.mem_powerset.mp hB hxB) hxT,
              fun hxt ↦ by subst hxt; exact ⟨ht, Or.inl rfl⟩⟩⟩, by
            ext x
            have hxB_sub := Finset.mem_powerset.mp hB
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_compl]
            exact ⟨fun ⟨hxtB, hnxT⟩ ↦ hxtB.resolve_left (fun hxt ↦ hnxT (hxt ▸ ht)),
              fun hxB ↦ ⟨Or.inr hxB, Finset.mem_compl.mp (hxB_sub hxB)⟩⟩⟩)
          (fun J hJ ↦ ?_)
        have hTJ : J ∩ T = {t} := by rw [Finset.inter_comm, (Finset.mem_filter.mp hJ).2]
        have huJ : J = {t} ∪ (J ∩ Tᶜ) := by
          rw [← hTJ]
          ext x; by_cases hx : x ∈ T <;> simp
        have hdisj : Disjoint ({t} : Finset ι) (J ∩ Tᶜ) := by
          rw [Finset.disjoint_singleton_left]
          exact fun hm ↦ Finset.mem_compl.mp (Finset.mem_inter.mp hm).2 ht
        have hcJ : J.card = 1 + (J ∩ Tᶜ).card := by
          conv_lhs => rw [huJ]
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
        have hle_B : (J ∩ Tᶜ).card ≤ (Tᶜ).card := Finset.card_le_card Finset.inter_subset_right
        have hsub : Fintype.card ι - J.card = (T.card - 1) + ((Tᶜ).card - (J ∩ Tᶜ).card) := by
          omega
        dsimp [bernWeight]
        rw [hsub, hcJ, pow_add, pow_one, pow_add]
        ring
      rw [hbij, ← Finset.mul_sum, sum_powerset_bernTerm, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro J h1 h2
    exact hne (Finset.singleton_injective
      ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

private lemma sum_bernWeight_mul_sqrt_inter_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset ι) :
    (∑ J : Finset ι, bernWeight p J * Real.sqrt ((S ∩ J).card : ℝ)) ≤
      Real.sqrt p * Real.sqrt (S.card : ℝ) := by
  have hpt : ∀ J : Finset ι, bernWeight p J * Real.sqrt ((S ∩ J).card : ℝ) =
      Real.sqrt (bernWeight p J) * Real.sqrt (bernWeight p J * ((S ∩ J).card : ℝ)) := fun J ↦ by
    have hw := bernWeight_nonneg hp0 hp1 J
    rw [Real.sqrt_mul hw, ← mul_assoc, Real.mul_self_sqrt hw]
  simp_rw [hpt]
  refine (Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun J ↦ Real.sqrt (bernWeight p J))
    (fun J ↦ Real.sqrt (bernWeight p J * ((S ∩ J).card : ℝ)))).trans_eq ?_
  have h1 : (∑ J : Finset ι, Real.sqrt (bernWeight p J) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt (bernWeight_nonneg hp0 hp1 _)]
    exact sum_bernWeight_eq_one p
  have h2 : (∑ J : Finset ι, Real.sqrt (bernWeight p J * ((S ∩ J).card : ℝ)) ^ 2) =
      p * (S.card : ℝ) := by
    have hsq : ∀ J : Finset ι, Real.sqrt (bernWeight p J * ((S ∩ J).card : ℝ)) ^ 2 =
        bernWeight p J * ∑ i ∈ S, (if i ∈ J then (1 : ℝ) else 0) := fun J ↦ by
      rw [Real.sq_sqrt (mul_nonneg (bernWeight_nonneg hp0 hp1 J) (Nat.cast_nonneg _)),
        Finset.sum_boole]
      rfl
    simp_rw [hsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i ∈ S,
        (∑ J : Finset ι, bernWeight p J * (if i ∈ J then (1 : ℝ) else 0)) = p := fun i _ ↦ by
      simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      exact sum_bernWeight_mem_eq p i
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [h1, Real.sqrt_one, one_mul, h2, Real.sqrt_mul hp0]

private lemma one_sub_mul_le_pow_le_one {p : ℝ} (hp1 : p ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * p ≤ (1 - p) ^ m := by
  have h := one_add_mul_le_pow (a := -p) (by linarith) m
  simpa only [sub_eq_add_neg, mul_neg] using h

private lemma exists_dyadic_scale {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    ∃ k ∈ Finset.range (m + 1), 2 ^ k ≤ s ∧ s < 2 ^ (k + 1) := by
  suffices ∀ r : ℕ, 1 ≤ r → ∃ k : ℕ, k ≤ r ∧ 2 ^ k ≤ r ∧ r < 2 ^ (k + 1) by
    obtain ⟨k, hkr, hlo, hhi⟩ := this s hs1
    exact ⟨k, Finset.mem_range.mpr (by omega), hlo, hhi⟩
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr1
    by_cases hr2 : r < 2
    · have hr_eq : r = 1 := by omega
      subst hr_eq
      exact ⟨0, Nat.zero_le _, by norm_num, by norm_num⟩
    · have hdiv1 : 1 ≤ r / 2 := by omega
      have hdiv_lt : r / 2 < r := Nat.div_lt_self (by omega) one_lt_two
      obtain ⟨k, hkle, hlo, hhi⟩ := ih (r / 2) hdiv_lt hdiv1
      refine ⟨k + 1, by omega, ?_, ?_⟩ <;> rw [pow_succ'] <;> omega

private lemma sum_inv_sqrt_two_pow_le_four (N : ℕ) :
    (∑ k ∈ Finset.range N, ((1 / Real.sqrt 2) ^ k : ℝ)) ≤ 4 := by
  let r : ℝ := 1 / Real.sqrt 2
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ 3 / 4 := by
    have hsq : r ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      dsimp [r]; rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
    nlinarith
  have htel : (1 - r) * ∑ k ∈ Finset.range N, r ^ k = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hrN_nn : 0 ≤ r ^ N := pow_nonneg hr_nn N
  have hprod : (1 / 4 : ℝ) * ∑ k ∈ Finset.range N, r ^ k ≤ 1 := by
    calc (1 / 4 : ℝ) * ∑ k ∈ Finset.range N, r ^ k
        ≤ (1 - r) * ∑ k ∈ Finset.range N, r ^ k :=
          mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun k _ ↦ pow_nonneg hr_nn k)
      _ = 1 - r ^ N := htel
      _ ≤ 1 := by linarith
  linarith

/-- **One-Sided Undirected Talagrand Sensitivity Inequality**: for every finite index type $\iota$
and every Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$,
$\frac{1}{8}\,\mathrm{Var}_{0, 1}(f) \le \mathbb{E}_x[\sqrt{\mathrm{sens}^{1 \to 0}_f(x)}]$. -/
theorem one_eighth_boolVar_le_cubeExpect_sqrt_oneSidedSensitivity {ι : Type*} [Fintype ι]
    (f : (ι → Bool) → Bool) :
    (1 / 8 : ℝ) * boolVar f ≤ cubeExpect (fun x ↦ Real.sqrt (oneSidedSensitivity f x : ℝ)) := by
  classical
  let h : Ω[ι] → ℝ := fun x ↦ σ (f x)
  let E : ℝ := cubeExpect (fun x ↦ Real.sqrt (oneSidedSensitivity f x : ℝ))
  have hE_nn : 0 ≤ E := cubeExpect_nonneg fun _ ↦ Real.sqrt_nonneg _
  have hscale : ∀ k : ℕ,
      (∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ 2 ^ k ≤ T.card ∧ T.card < 2 ^ (k + 1)),
        fourierCoeff h T ^ 2) ≤
        8 * ((1 / Real.sqrt 2) ^ k) * E := fun k ↦ by
    let p : ℝ := 1 / (4 * (2 : ℝ) ^ k)
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      dsimp [p]
      have hden : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
        linarith
      exact div_le_one_of_le₀ hden (by positivity)
    have hsqrt_p : Real.sqrt p = (1 / 2 : ℝ) * (1 / Real.sqrt 2) ^ k := by
      have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * (1 / Real.sqrt 2) ^ k := by positivity
      rw [← Real.sqrt_sq hrhs_nn]
      congr 1
      dsimp [p]
      rw [mul_pow, div_pow, one_pow, ← pow_mul, mul_comm k 2, pow_mul, div_pow, one_pow,
        Real.sq_sqrt zero_le_two, div_pow, one_pow]
      field_simp; norm_num
    have hJ_bound : ∀ J : Finset ι,
        (∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ (T ∩ J).card = 1), fourierCoeff h T ^ 2) ≤
          2 * cubeExpect (fun x ↦ Real.sqrt ((oneSidedSensitiveCoords f x ∩ J).card : ℝ)) :=
      fun J ↦ by
        rw [← cubeExpect_fourierWeight_one_subcubeMerge J h]
        have hpt_u : ∀ u : Ω[↥(Jᶜ)],
            fourierWeight 1 (fun w : Ω[↥J] ↦ h (subcubeMerge J w u)) ≤
              2 * cubeExpect (fun w : Ω[↥J] ↦
                Real.sqrt (oneSidedSensitivity (fun w' ↦ f (subcubeMerge J w' u)) w : ℝ)) :=
          fun u ↦ fourierWeight_one_le_two_mul_cubeExpect_sqrt_oneSided
            (fun w' ↦ f (subcubeMerge J w' u))
        refine (cubeExpect_mono hpt_u).trans_eq ?_
        rw [cubeExpect_smul]
        congr 1
        simp_rw [oneSidedSensitivity_subcubeMerge]
        exact (cubeExpect_subcubeMerge J
          (fun x ↦ Real.sqrt ((oneSidedSensitiveCoords f x ∩ J).card : ℝ))).symm
    have hsum_J :
        (∑ J : Finset ι, bernWeight p J *
          ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ (T ∩ J).card = 1), fourierCoeff h T ^ 2) ≤
          2 * Real.sqrt p * E := by
      calc ∑ J : Finset ι, bernWeight p J *
            ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ (T ∩ J).card = 1), fourierCoeff h T ^ 2
          ≤ ∑ J : Finset ι, bernWeight p J *
              (2 * cubeExpect (fun x ↦ Real.sqrt ((oneSidedSensitiveCoords f x ∩ J).card : ℝ))) :=
            Finset.sum_le_sum fun J _ ↦ mul_le_mul_of_nonneg_left (hJ_bound J)
              (bernWeight_nonneg hp0 hp1 J)
        _ = 2 * cubeExpect (fun x ↦ ∑ J : Finset ι,
              bernWeight p J * Real.sqrt ((oneSidedSensitiveCoords f x ∩ J).card : ℝ)) := by
            have hrew : ∀ J : Finset ι,
                bernWeight p J *
                  (2 * cubeExpect
                    (fun x ↦ Real.sqrt ((oneSidedSensitiveCoords f x ∩ J).card : ℝ))) =
                2 * cubeExpect (fun x ↦
                  bernWeight p J * Real.sqrt ((oneSidedSensitiveCoords f x ∩ J).card : ℝ)) :=
              fun J ↦ by rw [cubeExpect_smul]; ring
            simp_rw [hrew]
            rw [← Finset.mul_sum, ← cubeExpect_sum]
        _ ≤ 2 * cubeExpect (fun x ↦
              Real.sqrt p * Real.sqrt ((oneSidedSensitiveCoords f x).card : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (cubeExpect_mono fun x ↦ sum_bernWeight_mul_sqrt_inter_le hp0 hp1 _) zero_le_two
        _ = 2 * Real.sqrt p * E := by
            rw [cubeExpect_smul, mul_assoc]
            rfl
    have hlhs_eq :
        (∑ J : Finset ι, bernWeight p J *
          ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ (T ∩ J).card = 1), fourierCoeff h T ^ 2) =
          ∑ T : Finset ι, ((T.card : ℝ) * p * (1 - p) ^ (T.card - 1)) * fourierCoeff h T ^ 2 := by
      have hflt_J : ∀ J : Finset ι,
          bernWeight p J *
            (∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ (T ∩ J).card = 1),
              fourierCoeff h T ^ 2) =
          ∑ T : Finset ι,
            (if (T ∩ J).card = 1 then bernWeight p J else 0) * fourierCoeff h T ^ 2 :=
        fun J ↦ by
          rw [Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun T _ ↦ by split_ifs <;> ring
      simp_rw [hflt_J]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← Finset.sum_mul, ← Finset.sum_filter, sum_bernWeight_card_inter_eq_one]
    rw [hlhs_eq] at hsum_J
    have hcoeff_ge : ∀ T ∈ Finset.univ.filter
        (fun T : Finset ι ↦ 2 ^ k ≤ T.card ∧ T.card < 2 ^ (k + 1)),
        (1 / 8 : ℝ) ≤ (T.card : ℝ) * p * (1 - p) ^ (T.card - 1) := fun T hT ↦ by
      obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hT).2
      have hlo_r : (2 : ℝ) ^ k ≤ (T.card : ℝ) := by exact_mod_cast hlo
      have htp : (1 / 4 : ℝ) ≤ (T.card : ℝ) * p := by
        calc (1 / 4 : ℝ) = (2 : ℝ) ^ k / (4 * (2 : ℝ) ^ k) := by field_simp
          _ ≤ (T.card : ℝ) / (4 * (2 : ℝ) ^ k) :=
              div_le_div_of_nonneg_right hlo_r (by positivity)
          _ = (T.card : ℝ) * p := by dsimp [p]; ring
      have hsub_le : ((T.card - 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
        have hnat : T.card - 1 ≤ 2 * 2 ^ k := by rw [pow_succ'] at hhi; omega
        exact_mod_cast hnat
      have hbern : (1 / 2 : ℝ) ≤ (1 - p) ^ (T.card - 1) := by
        have h1 := one_sub_mul_le_pow_le_one hp1 (T.card - 1)
        have hmp : ((T.card - 1 : ℕ) : ℝ) * p ≤ 1 / 2 := by
          calc ((T.card - 1 : ℕ) : ℝ) * p ≤ (2 * (2 : ℝ) ^ k) * p :=
                mul_le_mul_of_nonneg_right hsub_le hp0
            _ = 1 / 2 := by dsimp [p]; field_simp; norm_num
        linarith
      calc (1 / 8 : ℝ) = (1 / 4) * (1 / 2) := by norm_num
        _ ≤ ((T.card : ℝ) * p) * (1 - p) ^ (T.card - 1) :=
            mul_le_mul htp hbern (by norm_num) (by positivity)
    have hsub_sum :
        (1 / 8 : ℝ) *
          (∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ 2 ^ k ≤ T.card ∧ T.card < 2 ^ (k + 1)),
            fourierCoeff h T ^ 2) ≤
          ∑ T : Finset ι,
            ((T.card : ℝ) * p * (1 - p) ^ (T.card - 1)) * fourierCoeff h T ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun T hT ↦
        mul_le_mul_of_nonneg_right (hcoeff_ge T hT) (sq_nonneg _)).trans ?_
      exact Finset.sum_le_univ_sum_of_nonneg fun T ↦
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp0)
          (pow_nonneg (by linarith) _)) (sq_nonneg _)
    have hcomb := hsub_sum.trans hsum_J
    rw [hsqrt_p] at hcomb
    linarith
  have hvar_cov : cubeVar h ≤
      ∑ k ∈ Finset.range (Fintype.card ι + 1),
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ 2 ^ k ≤ T.card ∧ T.card < 2 ^ (k + 1)),
          fourierCoeff h T ^ 2 := by
    have hvar_eq : cubeVar h =
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ 1 ≤ T.card), fourierCoeff h T ^ 2 := by
      rw [cubeVar_eq_sub, parseval, ← fourierWeight_zero_eq, fourierWeight_def,
        Finset.powersetCard_zero, Finset.sum_singleton]
      have hsplit : (Finset.univ : Finset (Finset ι)) =
          insert ∅ (Finset.univ.filter (fun T : Finset ι ↦ 1 ≤ T.card)) := by
        ext T
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
        by_cases hT : T = ∅
        · exact Or.inl hT
        · exact Or.inr (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hT))
      conv_lhs => arg 1; rw [hsplit, Finset.sum_insert (by simp)]
      ring
    rw [hvar_eq, ← Finset.sum_biUnion]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
      have h1 : 1 ≤ T.card := (Finset.mem_filter.mp hT).2
      have h2 : T.card ≤ Fintype.card ι := T.card_le_univ
      obtain ⟨k, hk, hlo, hhi⟩ := exists_dyadic_scale h1 h2
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hlo, hhi⟩⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro T h1 h2
      obtain ⟨hlo1, hhi1⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨hlo2, hhi2⟩ := (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
        omega
      · have hle : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
        omega
  have hvar_le : 4 * boolVar f ≤ 32 * E := by
    calc 4 * boolVar f = cubeVar h := (cubeVar_boolSign_comp f).symm
      _ ≤ ∑ k ∈ Finset.range (Fintype.card ι + 1),
            ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ 2 ^ k ≤ T.card ∧ T.card < 2 ^ (k + 1)),
              fourierCoeff h T ^ 2 := hvar_cov
      _ ≤ ∑ k ∈ Finset.range (Fintype.card ι + 1), 8 * ((1 / Real.sqrt 2) ^ k) * E :=
          Finset.sum_le_sum fun k _ ↦ hscale k
      _ = 8 * (∑ k ∈ Finset.range (Fintype.card ι + 1), (1 / Real.sqrt 2) ^ k) * E := by
          simp_rw [mul_assoc]
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
      _ ≤ 8 * 4 * E :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sum_inv_sqrt_two_pow_le_four _) (by norm_num)) hE_nn
      _ = 32 * E := by ring
  linarith

end SubcubeAndRestrictions

end BooleanFunction

end
