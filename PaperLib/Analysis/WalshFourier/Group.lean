module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count

/-!
# Walsh–Paley Dyadic Group, Haar Probability Measure, and Cylinder Partitions

This module defines the Walsh–Paley dyadic group $G = (\mathbb{Z}_2)^{\mathbb{N}}$, its standard
coordinate basis vectors $e_n$, its normalized Haar probability measure $\mu$ constructed as the
infinite product of the uniform probability measure on $\mathbb{Z}_2$, dyadic cylinder neighborhoods
$I_n(x)$ and $I_n = I_n(0)$, and the disjoint dyadic decompositions of $\overline{I_M} = G \setminus
I_M$.

## Main declarations

* `MeasureTheory.WalshFourier.DyadicGroup`: the compact Abelian group $(\mathbb{Z}_2)^{\mathbb{N}}$.
* `MeasureTheory.WalshFourier.basisVec`: the $n$-th standard unit vector $e_n \in G$.
* `MeasureTheory.WalshFourier.bitHaar`, `MeasureTheory.WalshFourier.haarMeasure`: uniform
  probability measure on $\mathbb{Z}_2$ and translation-invariant Haar probability measure on $G$.
* `MeasureTheory.WalshFourier.cylinder`, `MeasureTheory.WalshFourier.originCylinder`: dyadic
  cylinder neighborhoods $I_n(x)$ and $I_n = I_n(0)$.
* `MeasureTheory.WalshFourier.haarMeasure_cylinder`,
  `MeasureTheory.WalshFourier.haarMeasure_real_cylinder`: exact measure $2^{-n}$ of $I_n(x)$.
* `MeasureTheory.WalshFourier.measurePreserving_add_left`: translation invariance of
  `haarMeasure`.
* `MeasureTheory.WalshFourier.compl_originCylinder_eq_biUnion_diff`,
  `MeasureTheory.WalshFourier.compl_originCylinder_eq_biUnion_cylinder`: the disjoint cylinder
  decompositions of $\overline{I_M}$.

## References

* Nika Areshidze, Davit Baramidze, Lars-Erik Persson, George Tephnadze, *Weighted maximal
  operators of Fej\'er means of Walsh-Fourier series in the martingale Hardy space $H_{1/2}$*,
  arXiv:2302.12302 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace MeasureTheory.WalshFourier

/-! ### 1. The Walsh–Paley Dyadic Group and Basis Vectors -/

/-- The Walsh–Paley dyadic group $G = (\mathbb{Z}_2)^{\mathbb{N}}$ with coordinatewise addition
modulo $2$ and the product discrete topology. -/
abbrev DyadicGroup : Type := ℕ → ZMod 2

theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every element of `DyadicGroup` has order at most $2$: `x + x = 0`. -/
@[scoped simp, scoped grind =]
theorem dyadicGroup_add_self (x : DyadicGroup) : x + x = 0 := by
  ext k
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_eq_zero_or_one (x k) with h0 | h1
  · rw [h0, zero_add]
  · rw [h1]
    decide

/-- Subtraction equals addition in `DyadicGroup`: `x - y = x + y`. -/
@[scoped simp]
theorem dyadicGroup_sub_eq_add (x y : DyadicGroup) : x - y = x + y := by
  rw [sub_eq_add_neg]
  congr 1
  ext k
  have hy : y k + y k = 0 := congrFun (dyadicGroup_add_self y) k
  exact neg_eq_iff_add_eq_zero.2 hy

/-- Negation is the identity in `DyadicGroup`. -/
@[scoped simp]
theorem dyadicGroup_neg (x : DyadicGroup) : -x = x := by
  simpa using (dyadicGroup_sub_eq_add 0 x)

/-- Adding `t` twice cancels in `DyadicGroup`. -/
@[scoped simp]
theorem dyadicGroup_add_cancel_right (x t : DyadicGroup) : x + t + t = x := by
  rw [add_assoc, dyadicGroup_add_self, add_zero]

/-- Adding `x` on the left twice cancels in `DyadicGroup`. -/
@[scoped simp]
theorem dyadicGroup_add_cancel_left (x t : DyadicGroup) : x + (x + t) = t := by
  rw [← add_assoc, dyadicGroup_add_self, zero_add]

/-- The $n$-th coordinate basis vector $e_n = (0, \dots, 0, 1, 0, \dots) \in G$. -/
def basisVec (n : ℕ) : DyadicGroup := fun k ↦ if k = n then 1 else 0

theorem basisVec_def (n : ℕ) : basisVec n = fun k ↦ if k = n then 1 else 0 := rfl

@[simp, grind =]
theorem basisVec_apply (n k : ℕ) : basisVec n k = if k = n then 1 else 0 := rfl

theorem basisVec_self (n : ℕ) : basisVec n n = 1 := ite_eq_left rfl

theorem basisVec_ne {n k : ℕ} (h : k ≠ n) : basisVec n k = 0 := ite_eq_right h

theorem basisVec_injective : Function.Injective basisVec := by
  intro m n h
  by_contra hmn
  have h1 := congrFun h m
  simp [basisVec, hmn] at h1

/-! ### 2. Normalized Haar Measure on `ZMod 2` and `DyadicGroup` -/

/-- Discrete measurable space on `ZMod 2`. -/
scoped instance instMeasurableSpaceZModTwo : MeasurableSpace (ZMod 2) := ⊤

scoped instance instDiscreteMeasurableSpaceZModTwo : DiscreteMeasurableSpace (ZMod 2) :=
  ⟨fun _ ↦ trivial⟩

/-- Normalized Haar probability measure on `ZMod 2`, giving mass `1/2` to each singleton. -/
noncomputable def bitHaar : Measure (ZMod 2) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.count

theorem bitHaar_def : bitHaar = (2 : ℝ≥0∞)⁻¹ • Measure.count := rfl

@[simp]
theorem bitHaar_singleton (a : ZMod 2) : bitHaar {a} = (2 : ℝ≥0∞)⁻¹ := by
  simp [bitHaar]

theorem bitHaar_univ : bitHaar Set.univ = 1 := by
  have huniv : (Set.univ : Set (ZMod 2)) = {0} ∪ {1} := by
    ext x
    rcases zmod2_eq_zero_or_one x with rfl | rfl <;> simp
  rw [huniv, measure_union (by simp) (by simp), bitHaar_singleton, bitHaar_singleton,
    ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

instance instIsProbabilityMeasureBitHaar : IsProbabilityMeasure bitHaar := ⟨bitHaar_univ⟩

/-- Translation invariance of `bitHaar` under addition in `ZMod 2`. -/
theorem bitHaar_map_add_left (a : ZMod 2) : bitHaar.map (fun b ↦ a + b) = bitHaar := by
  ext s _
  rw [Measure.map_apply (measurable_of_countable _)
      (DiscreteMeasurableSpace.forall_measurableSet s),
    bitHaar_def, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [Measure.count_apply (DiscreteMeasurableSpace.forall_measurableSet _),
    Measure.count_apply (DiscreteMeasurableSpace.forall_measurableSet s)]
  have hbij : (fun b ↦ a + b) ⁻¹' s = (fun b ↦ b - a) '' s := by
    ext b
    simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun h ↦ ⟨a + b, h, add_sub_cancel_left a b⟩, fun ⟨y, hy, hyb⟩ ↦ by
      subst hyb
      simpa [add_sub_cancel] using hy⟩
  rw [hbij, Function.Injective.encard_image (fun x y h ↦ sub_left_inj.1 h) s]

/-- Normalized Haar probability measure on the Walsh–Paley dyadic group `DyadicGroup`. -/
noncomputable def haarMeasure : Measure DyadicGroup :=
  Measure.infinitePi (fun _ : ℕ ↦ bitHaar)

theorem haarMeasure_def : haarMeasure = Measure.infinitePi (fun _ : ℕ ↦ bitHaar) := rfl

instance instIsProbabilityMeasureHaarMeasure : IsProbabilityMeasure haarMeasure := by
  rw [haarMeasure_def]
  infer_instance

theorem haarMeasure_univ : haarMeasure Set.univ = 1 := measure_univ

/-- Left translation `y ↦ x + y` is measurable on `DyadicGroup`. -/
theorem measurable_add_left_dyadic (x : DyadicGroup) :
    Measurable (fun y : DyadicGroup ↦ x + y) :=
  Measurable.of_eval fun k ↦
    (measurable_of_countable (fun b : ZMod 2 ↦ x k + b)).comp (measurable_pi_apply k)

/-- Left translation by any `x : DyadicGroup` preserves `haarMeasure`. -/
theorem measurePreserving_add_left (x : DyadicGroup) :
    MeasurePreserving (fun y : DyadicGroup ↦ x + y) haarMeasure haarMeasure := by
  refine ⟨measurable_add_left_dyadic x, ?_⟩
  rw [haarMeasure_def]
  refine Measure.eq_infinitePi (fun _ ↦ bitHaar) fun s t ht ↦ ?_
  have hpre : (fun y : DyadicGroup ↦ x + y) ⁻¹' (Set.pi s t) =
      Set.pi s (fun i ↦ (fun b ↦ x i + b) ⁻¹' t i) := by
    ext y
    simp
  have hpi : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i hi ↦ ht i hi
  rw [Measure.map_apply (measurable_add_left_dyadic x) hpi, hpre,
    Measure.infinitePi_pi _ (fun i _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← Measure.map_apply (measurable_of_countable _) (ht i hi), bitHaar_map_add_left]

/-- Right translation by any `x : DyadicGroup` preserves `haarMeasure`. -/
theorem measurePreserving_add_right (x : DyadicGroup) :
    MeasurePreserving (fun y : DyadicGroup ↦ y + x) haarMeasure haarMeasure := by
  simpa only [add_comm] using measurePreserving_add_left x

/-- Measurable equivalence given by translation `y ↦ x + y` on `DyadicGroup`. -/
def addLeftMeasurableEquiv (x : DyadicGroup) : DyadicGroup ≃ᵐ DyadicGroup where
  toFun y := x + y
  invFun y := x + y
  left_inv y := dyadicGroup_add_cancel_left x y
  right_inv y := dyadicGroup_add_cancel_left x y
  measurable_toFun := measurable_add_left_dyadic x
  measurable_invFun := measurable_add_left_dyadic x

/-- Integral invariance under dyadic translation `y ↦ x + y`. -/
theorem integral_add_left_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : DyadicGroup) (f : DyadicGroup → E) :
    ∫ y, f (x + y) ∂haarMeasure = ∫ y, f y ∂haarMeasure :=
  (measurePreserving_add_left x).integral_comp' (f := addLeftMeasurableEquiv x) f

/-- Set integral translation invariance on `DyadicGroup`. -/
theorem setIntegral_add_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : DyadicGroup) {s : Set DyadicGroup} (_hs : MeasurableSet s) (f : DyadicGroup → E) :
    ∫ y in s, f (x + y) ∂haarMeasure = ∫ u in (fun y ↦ x + y) '' s, f u ∂haarMeasure := by
  have hmap : MeasurePreserving (fun y : DyadicGroup ↦ x + y) haarMeasure haarMeasure :=
    measurePreserving_add_left x
  have hemb : MeasurableEmbedding (fun y : DyadicGroup ↦ x + y) :=
    (addLeftMeasurableEquiv x).measurableEmbedding
  have hinj : Function.Injective (fun y : DyadicGroup ↦ x + y) := hemb.injective
  have hres := hmap.setIntegral_preimage_emb hemb f ((fun y ↦ x + y) '' s)
  calc
    ∫ y in s, f (x + y) ∂haarMeasure
        = ∫ y in (fun y ↦ x + y) ⁻¹' ((fun y ↦ x + y) '' s), f (x + y) ∂haarMeasure := by
          rw [Set.preimage_image_eq s hinj]
    _ = ∫ u in (fun y ↦ x + y) '' s, f u ∂haarMeasure := hres

/-! ### 3. Dyadic Cylinder Neighborhoods $I_n(x)$ and $I_n$ -/

/-- The dyadic cylinder interval $I_n(x) = \{y \in G : y_0 = x_0, \dots, y_{n-1} = x_{n-1}\}$. -/
def cylinder (n : ℕ) (x : DyadicGroup) : Set DyadicGroup :=
  {y : DyadicGroup | ∀ k < n, y k = x k}

/-- The dyadic cylinder neighborhood of the identity $I_n = I_n(0)$. -/
def originCylinder (n : ℕ) : Set DyadicGroup := cylinder n 0

theorem cylinder_def (n : ℕ) (x : DyadicGroup) :
    cylinder n x = {y : DyadicGroup | ∀ k < n, y k = x k} := rfl

theorem originCylinder_def (n : ℕ) : originCylinder n = cylinder n 0 := rfl

@[simp, grind =]
theorem mem_cylinder {n : ℕ} {x y : DyadicGroup} :
    y ∈ cylinder n x ↔ ∀ k < n, y k = x k := Iff.rfl

@[simp, grind =]
theorem mem_originCylinder {n : ℕ} {y : DyadicGroup} :
    y ∈ originCylinder n ↔ ∀ k < n, y k = 0 := Iff.rfl

@[simp]
theorem cylinder_zero (x : DyadicGroup) : cylinder 0 x = Set.univ := by
  ext y
  simp

@[simp]
theorem originCylinder_zero : originCylinder 0 = Set.univ := cylinder_zero 0

theorem self_mem_cylinder (n : ℕ) (x : DyadicGroup) : x ∈ cylinder n x :=
  fun _ _ ↦ rfl

theorem zero_mem_originCylinder (n : ℕ) : (0 : DyadicGroup) ∈ originCylinder n :=
  self_mem_cylinder n 0

theorem cylinder_antitone (x : DyadicGroup) : Antitone (fun n ↦ cylinder n x) := by
  intro m n hmn y hy k hk
  exact hy k (hk.trans_le hmn)

theorem originCylinder_antitone : Antitone originCylinder :=
  cylinder_antitone 0

theorem cylinder_eq_pi (n : ℕ) (x : DyadicGroup) :
    cylinder n x = Set.pi (Finset.range n) (fun k ↦ {x k}) := by
  ext y
  simp

@[measurability]
theorem measurableSet_cylinder (n : ℕ) (x : DyadicGroup) : MeasurableSet (cylinder n x) := by
  rw [cylinder_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _)
    (fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)

@[measurability]
theorem measurableSet_originCylinder (n : ℕ) : MeasurableSet (originCylinder n) :=
  measurableSet_cylinder n 0

/-- Exact Haar measure of any dyadic cylinder `I_n(x)`: `μ(I_n(x)) = 2^(-n)`. -/
@[simp]
theorem haarMeasure_cylinder (n : ℕ) (x : DyadicGroup) :
    haarMeasure (cylinder n x) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [cylinder_eq_pi, haarMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _)]
  simp

/-- Real-valued Haar measure of `I_n(x)`: `μ.real (I_n(x)) = 2^(-n)`. -/
@[simp]
theorem haarMeasure_real_cylinder (n : ℕ) (x : DyadicGroup) :
    haarMeasure.real (cylinder n x) = (2 : ℝ)⁻¹ ^ n := by
  rw [measureReal_def, haarMeasure_cylinder, ENNReal.toReal_pow]
  norm_num

@[simp]
theorem haarMeasure_originCylinder (n : ℕ) :
    haarMeasure (originCylinder n) = (2 : ℝ≥0∞)⁻¹ ^ n :=
  haarMeasure_cylinder n 0

@[simp]
theorem haarMeasure_real_originCylinder (n : ℕ) :
    haarMeasure.real (originCylinder n) = (2 : ℝ)⁻¹ ^ n :=
  haarMeasure_real_cylinder n 0

theorem cylinder_eq_of_mem {n : ℕ} {x y : DyadicGroup} (h : y ∈ cylinder n x) :
    cylinder n y = cylinder n x := by
  ext z
  simp only [mem_cylinder]
  exact ⟨fun hzy k hk ↦ (hzy k hk).trans (h k hk), fun hzx k hk ↦ (hzx k hk).trans (h k hk).symm⟩

theorem cylinder_disjoint_of_notMem {n : ℕ} {x y : DyadicGroup} (h : y ∉ cylinder n x) :
    Disjoint (cylinder n x) (cylinder n y) := by
  refine Set.disjoint_left.2 fun z hzx hzy ↦ h fun k hk ↦ ?_
  exact (hzy k hk).symm.trans (hzx k hk)

theorem cylinder_subset_or_disjoint {m n : ℕ} (hmn : m ≤ n) (x y : DyadicGroup) :
    cylinder n y ⊆ cylinder m x ∨ Disjoint (cylinder n y) (cylinder m x) := by
  by_cases hy : y ∈ cylinder m x
  · exact Or.inl ((cylinder_antitone y hmn).trans (cylinder_eq_of_mem hy).le)
  · refine Or.inr (Set.disjoint_left.2 fun z hzy hzx ↦ ?_)
    exact (cylinder_disjoint_of_notMem hy).le_bot ⟨hzx, cylinder_antitone y hmn hzy⟩

theorem add_mem_cylinder_iff {n : ℕ} {x y t : DyadicGroup} :
    x + t ∈ cylinder n y ↔ t ∈ cylinder n (x + y) := by
  simp only [mem_cylinder, Pi.add_apply]
  refine forall₂_congr fun k _ ↦ ?_
  constructor
  · intro h
    rw [← h, ← add_assoc]
    have hx : x k + x k = 0 := congrFun (dyadicGroup_add_self x) k
    rw [hx, zero_add]
  · intro h
    rw [h, ← add_assoc]
    have hx : x k + x k = 0 := congrFun (dyadicGroup_add_self x) k
    rw [hx, zero_add]

theorem add_mem_cylinder_self_iff {n : ℕ} {x t : DyadicGroup} :
    x + t ∈ cylinder n x ↔ t ∈ originCylinder n := by
  rw [add_mem_cylinder_iff, dyadicGroup_add_self, originCylinder_def]

theorem image_add_left_originCylinder (n : ℕ) (x : DyadicGroup) :
    (fun t : DyadicGroup ↦ x + t) '' originCylinder n = cylinder n x := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact add_mem_cylinder_self_iff.2 ht
  · intro hy
    refine ⟨x + y, ?_, by simp⟩
    exact add_mem_cylinder_iff.2 (by simpa using hy)

theorem setIntegral_add_left_originCylinder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (x : DyadicGroup) (f : DyadicGroup → E) :
    ∫ t in originCylinder n, f (x + t) ∂haarMeasure = ∫ u in cylinder n x, f u ∂haarMeasure := by
  rw [setIntegral_add_left x (measurableSet_originCylinder n), image_add_left_originCylinder]

theorem add_mem_cylinder_of_mem_originCylinder {m n : ℕ} (hmn : n ≤ m) {x y t : DyadicGroup}
    (hx : x ∈ cylinder n y) (ht : t ∈ originCylinder m) :
    x + t ∈ cylinder n y := by
  intro k hk
  simp only [Pi.add_apply]
  have ht0 : t k = 0 := ht k (hk.trans_le hmn)
  rw [hx k hk, ht0, add_zero]

/-! ### 4. Disjoint Cylinder Partitions of $\overline{I_M}$ (Equation `(1)`) -/

/-- Every dyadic shell `I_n \ I_{n+1}` equals the cylinder `I_{n+1}(e_n)`. -/
theorem originCylinder_sdiff_succ_eq_cylinder_basisVec (n : ℕ) :
    originCylinder n \ originCylinder (n + 1) = cylinder (n + 1) (basisVec n) := by
  ext x
  simp only [Set.mem_sdiff, mem_originCylinder, mem_cylinder, basisVec_apply]
  constructor
  · rintro ⟨hn, hnot⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
    · simp [hlt.ne, hn k hlt]
    · simp only [↓reduceIte]
      by_contra hne
      rcases zmod2_eq_zero_or_one (x k) with h0 | h1
      · apply hnot
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjlt | rfl
        · exact hn j hjlt
        · exact h0
      · exact hne h1
  · intro h
    refine ⟨fun k hk ↦ ?_, fun hsucc ↦ ?_⟩
    · simpa [hk.ne] using h k (Nat.lt_succ_of_lt hk)
    · have h1 : x n = 1 := by simpa using h n (Nat.lt_succ_self n)
      have h0 : x n = 0 := hsucc n (Nat.lt_succ_self n)
      exact one_ne_zero (h1.symm.trans h0)

/-- Pairwise disjointness of the shells `I_i \ I_{i+1}` over `i : ℕ`. -/
theorem pairwise_disjoint_originCylinder_sdiff_succ :
    Pairwise (fun i j : ℕ ↦ Disjoint (originCylinder i \ originCylinder (i + 1))
      (originCylinder j \ originCylinder (j + 1))) := by
  have hlt : ∀ {i j : ℕ}, i < j → Disjoint (originCylinder i \ originCylinder (i + 1))
      (originCylinder j \ originCylinder (j + 1)) := fun hij ↦ by
    refine Set.disjoint_left.2 fun x hxi hxj ↦ ?_
    exact hxi.2 (originCylinder_antitone hij hxj.1)
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- First equality of `\eqref{1}`:
$\overline{I_M} = \bigsqcup_{i=0}^{M-1} (I_i \setminus I_{i+1})$. -/
theorem compl_originCylinder_eq_biUnion_diff (M : ℕ) :
    (originCylinder M)ᶜ =
      ⋃ i ∈ Finset.range M, (originCylinder i \ originCylinder (i + 1)) := by
  ext x
  simp only [Set.mem_compl_iff, mem_originCylinder, Set.mem_iUnion, Finset.mem_range, Set.mem_sdiff,
    exists_prop]
  constructor
  · intro hnot
    push Not at hnot
    let S : Set ℕ := {k : ℕ | x k ≠ 0}
    have hS : S.Nonempty := by
      obtain ⟨k, _, hkx⟩ := hnot
      exact ⟨k, hkx⟩
    classical
    let i := Nat.find hS
    have hi_spec : x i ≠ 0 := Nat.find_spec hS
    have hi_min : ∀ k < i, x k = 0 := fun k hk ↦ by
      by_contra hne
      exact Nat.find_min hS hk hne
    have hiM : i < M := by
      by_contra hge
      push Not at hge
      obtain ⟨k, hkM, hkx⟩ := hnot
      exact hkx (hi_min k (hkM.trans_le hge))
    exact ⟨i, hiM, hi_min, fun hsucc ↦ hi_spec (hsucc i (Nat.lt_succ_self i))⟩
  · rintro ⟨i, hiM, _, hnot⟩ hM
    exact hnot fun k hk ↦ hM k (hk.trans_le hiM)

private lemma exists_second_nonzero_or_none (M i : ℕ) (_hi : i < M) (x : DyadicGroup) :
    (∀ j, i < j → j < M → x j = 0) ∨
      ∃ l ∈ Finset.Ico (i + 1) M, x l = 1 ∧ ∀ j, i < j → j < l → x j = 0 := by
  by_cases hall : ∀ j, i < j → j < M → x j = 0
  · exact Or.inl hall
  · right
    push Not at hall
    let P : ℕ → Prop := fun j ↦ i < j ∧ j < M ∧ x j ≠ 0
    have hex : ∃ j, P j := hall
    classical
    let l := Nat.find hex
    have hl := Nat.find_spec hex
    refine ⟨l, Finset.mem_Ico.2 ⟨hl.1, hl.2.1⟩, ?_, fun j hij hjl ↦ ?_⟩
    · rcases zmod2_eq_zero_or_one (x l) with h0 | h1
      · exact False.elim (hl.2.2 h0)
      · exact h1
    · by_contra hne
      exact Nat.find_min hex hjl ⟨hij, hjl.trans hl.2.1, hne⟩

/-- Disjointness of `I_{l+1}(e_k + e_l)` and `I_{l'+1}(e_{k'} + e_{l'})` when `(k, l) ≠ (k', l')`
with `k < l` and `k' < l'`. -/
theorem disjoint_cylinder_basisVec_add_of_ne {k l k' l' : ℕ} (hkl : k < l) (hk'l' : k' < l')
    (hne : (k, l) ≠ (k', l')) :
    Disjoint (cylinder (l + 1) (basisVec k + basisVec l))
      (cylinder (l' + 1) (basisVec k' + basisVec l')) := by
  refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
  have h1 : x k = 1 := by simpa [hkl.ne] using hx k (by omega)
  have h2 : x l = 1 := by simpa [hkl.ne'] using hx l (by omega)
  have h1' : x k' = 1 := by simpa [hk'l'.ne] using hx' k' (by omega)
  have h2' : x l' = 1 := by simpa [hk'l'.ne'] using hx' l' (by omega)
  have hk_eq : k = k' := by
    by_contra hkk'
    rcases lt_or_gt_of_ne hkk' with hlt | hgt
    · have hk0 : x k = 0 := by simpa [hlt.ne, (hlt.trans hk'l').ne] using hx' k (by omega)
      exact one_ne_zero (h1.symm.trans hk0)
    · have hk'0 : x k' = 0 := by simpa [hgt.ne, (hgt.trans hkl).ne] using hx k' (by omega)
      exact one_ne_zero (h1'.symm.trans hk'0)
  subst hk_eq
  have hl_ne : l ≠ l' := fun heq ↦ hne (by simp [heq])
  rcases lt_or_gt_of_ne hl_ne with hlt | hgt
  · have hl0 : x l = 0 := by simpa [hkl.ne', hlt.ne] using hx' l (by omega)
    exact one_ne_zero (h2.symm.trans hl0)
  · have hl'0 : x l' = 0 := by simpa [hk'l'.ne', hgt.ne] using hx l' (by omega)
    exact one_ne_zero (h2'.symm.trans hl'0)

/-- Disjointness of `I_M(e_k)` and `I_M(e_{k'})` for `k ≠ k'` with `k, k' < M`. -/
theorem disjoint_cylinder_basisVec_of_ne {M k k' : ℕ} (hk : k < M) (_hk' : k' < M)
    (hne : k ≠ k') : Disjoint (cylinder M (basisVec k)) (cylinder M (basisVec k')) := by
  refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
  have h1 : x k = 1 := by simpa using hx k hk
  have h0 : x k = 0 := by simpa [hne] using hx' k hk
  exact one_ne_zero (h1.symm.trans h0)

/-- Disjointness between `I_{l+1}(e_k + e_l)` (`k < l < M`) and `I_M(e_{k'})` (`k' < M`). -/
theorem disjoint_cylinder_basisVec_add_cylinder_basisVec {M k l k' : ℕ} (hkl : k < l) (hl : l < M)
    (_hk' : k' < M) :
    Disjoint (cylinder (l + 1) (basisVec k + basisVec l)) (cylinder M (basisVec k')) := by
  refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
  have h1 : x k = 1 := by simpa [hkl.ne] using hx k (by omega)
  have h2 : x l = 1 := by simpa [hkl.ne'] using hx l (by omega)
  by_cases hkk' : k = k'
  · subst hkk'
    have hl0 : x l = 0 := by simpa [hkl.ne'] using hx' l hl
    exact one_ne_zero (h2.symm.trans hl0)
  · have hk0 : x k = 0 := by simpa [hkk'] using hx' k (hkl.trans hl)
    exact one_ne_zero (h1.symm.trans hk0)

/-- Second equality of `\eqref{1}`:
$\overline{I_M} = \bigl(\bigcup_{k=0}^{M-2} \bigcup_{l=k+1}^{M-1} I_{l+1}(e_k + e_l)\bigr)
\cup \bigl(\bigcup_{k=0}^{M-1} I_M(e_k)\bigr)$. -/
theorem compl_originCylinder_eq_biUnion_cylinder (M : ℕ) :
    (originCylinder M)ᶜ =
      (⋃ k ∈ Finset.range (M - 1), ⋃ l ∈ Finset.Ico (k + 1) M,
        cylinder (l + 1) (basisVec k + basisVec l)) ∪
      (⋃ k ∈ Finset.range M, cylinder M (basisVec k)) := by
  rw [compl_originCylinder_eq_biUnion_diff]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_sdiff, mem_originCylinder, Set.mem_union,
    Finset.mem_Ico, mem_cylinder, Pi.add_apply, basisVec_apply, exists_prop]
  constructor
  · rintro ⟨i, hiM, hi0, hnot⟩
    have hxi : x i = 1 := by
      rcases zmod2_eq_zero_or_one (x i) with h0 | h1
      · exfalso
        apply hnot
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hjlt | rfl
        · exact hi0 j hjlt
        · exact h0
      · exact h1
    rcases exists_second_nonzero_or_none M i hiM x with hall0 | ⟨l, hl, hxl, hmid0⟩
    · right
      refine ⟨i, hiM, fun j hjM ↦ ?_⟩
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · simp [hlt.ne, hi0 j hlt]
      · simp [hxi]
      · simp [hgt.ne', hall0 j hgt hjM]
    · left
      have hil : i + 1 ≤ l := (Finset.mem_Ico.1 hl).1
      have hlM : l < M := (Finset.mem_Ico.1 hl).2
      refine ⟨i, by omega, l, ⟨hil, hlM⟩, fun j hj ↦ ?_⟩
      rcases lt_trichotomy j i with hji | rfl | hij
      · simp [hji.ne, show j ≠ l by omega, hi0 j hji]
      · simp [show j ≠ l by omega, hxi]
      · rcases lt_trichotomy j l with hjl | rfl | hlj
        · simp [hij.ne', hjl.ne, hmid0 j hij hjl]
        · simp [show j ≠ i by omega, hxl]
        · omega
  · rintro (⟨k, hk, l, ⟨hkl, hlM⟩, hx⟩ | ⟨k, hk, hx⟩)
    · refine ⟨k, by omega, fun j hjk ↦ ?_, fun hsucc ↦ ?_⟩
      · have := hx j (by omega)
        simpa [hjk.ne, show j ≠ l by omega] using this
      · have hxk : x k = 1 := by simpa [show k ≠ l by omega] using hx k (by omega)
        exact one_ne_zero (hxk.symm.trans (hsucc k (Nat.lt_succ_self k)))
    · refine ⟨k, hk, fun j hjk ↦ ?_, fun hsucc ↦ ?_⟩
      · simpa [hjk.ne] using hx j (hjk.trans hk)
      · have hxk : x k = 1 := by simpa using hx k hk
        exact one_ne_zero (hxk.symm.trans (hsucc k (Nat.lt_succ_self k)))

/-- Set-integral splitting over `\overline{I_M}` along the first decomposition
$\bigsqcup_{i < M} (I_i \setminus I_{i+1})$. -/
theorem setIntegral_compl_originCylinder_eq_sum_diff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : ℕ) {f : DyadicGroup → E}
    (hf : IntegrableOn f (originCylinder M)ᶜ haarMeasure) :
    ∫ x in (originCylinder M)ᶜ, f x ∂haarMeasure =
      ∑ i ∈ Finset.range M, ∫ x in originCylinder i \ originCylinder (i + 1), f x ∂haarMeasure := by
  rw [compl_originCylinder_eq_biUnion_diff]
  refine integral_biUnion_finset (Finset.range M)
    (fun i _ ↦ (measurableSet_originCylinder i).diff (measurableSet_originCylinder (i + 1)))
    (fun i _ j _ hij ↦ pairwise_disjoint_originCylinder_sdiff_succ hij) fun i hi ↦ ?_
  refine hf.mono_set ?_
  rw [compl_originCylinder_eq_biUnion_diff]
  exact Set.subset_biUnion_of_mem (u := fun i ↦ originCylinder i \ originCylinder (i + 1))
    (Finset.mem_coe.2 hi)

/-- Set-integral splitting over `\overline{I_M}` along the second decomposition in `\eqref{1}`. -/
theorem setIntegral_compl_originCylinder_eq_sum_cylinder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (M : ℕ) {f : DyadicGroup → E}
    (hf : IntegrableOn f (originCylinder M)ᶜ haarMeasure) :
    ∫ x in (originCylinder M)ᶜ, f x ∂haarMeasure =
      (∑ k ∈ Finset.range (M - 1), ∑ l ∈ Finset.Ico (k + 1) M,
        ∫ x in cylinder (l + 1) (basisVec k + basisVec l), f x ∂haarMeasure) +
      (∑ k ∈ Finset.range M, ∫ x in cylinder M (basisVec k), f x ∂haarMeasure) := by
  let S1 : Set DyadicGroup := ⋃ k ∈ Finset.range (M - 1), ⋃ l ∈ Finset.Ico (k + 1) M,
    cylinder (l + 1) (basisVec k + basisVec l)
  let S2 : Set DyadicGroup := ⋃ k ∈ Finset.range M, cylinder M (basisVec k)
  have hcompl : (originCylinder M)ᶜ = S1 ∪ S2 := compl_originCylinder_eq_biUnion_cylinder M
  have hS2_meas : MeasurableSet S2 :=
    Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_cylinder _ _
  have hdisj12 : Disjoint S1 S2 := by
    refine Set.disjoint_left.2 fun x hx1 hx2 ↦ ?_
    simp only [S1, S2, Set.mem_iUnion, exists_prop] at hx1 hx2
    rcases hx1 with ⟨k, _, l, hl, hxl⟩
    rcases hx2 with ⟨k', hk', hxk'⟩
    have hl_ico := Finset.mem_Ico.1 hl
    exact (disjoint_cylinder_basisVec_add_cylinder_basisVec
      (Nat.succ_le_iff.1 hl_ico.1) hl_ico.2 (Finset.mem_range.1 hk')).le_bot ⟨hxl, hxk'⟩
  have hfS1 : IntegrableOn f S1 haarMeasure := hf.mono_set (hcompl ▸ Set.subset_union_left)
  have hfS2 : IntegrableOn f S2 haarMeasure := hf.mono_set (hcompl ▸ Set.subset_union_right)
  rw [hcompl, setIntegral_union hdisj12 hS2_meas hfS1 hfS2]
  congr 1
  · let P : Finset (ℕ × ℕ) := (Finset.range (M - 1)).biUnion
      (fun k ↦ (Finset.Ico (k + 1) M).image (fun l ↦ (k, l)))
    have hS1_eq : S1 = ⋃ p ∈ P, cylinder (p.2 + 1) (basisVec p.1 + basisVec p.2) := by
      ext x
      simp [S1, P]
    rw [hS1_eq]
    have hsum1 : ∫ x in ⋃ p ∈ P, cylinder (p.2 + 1) (basisVec p.1 + basisVec p.2),
          f x ∂haarMeasure =
        ∑ p ∈ P, ∫ x in cylinder (p.2 + 1) (basisVec p.1 + basisVec p.2), f x ∂haarMeasure := by
      refine integral_biUnion_finset P (fun _ _ ↦ measurableSet_cylinder _ _) ?_ ?_
      · intro p hp q hq hpq
        simp only [P, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_range, Finset.mem_image,
          Finset.mem_Ico, Set.mem_iUnion] at hp hq
        rcases hp with ⟨k₁, _, l₁, ⟨hk₁l₁, _⟩, rfl⟩
        rcases hq with ⟨k₂, _, l₂, ⟨hk₂l₂, _⟩, rfl⟩
        exact disjoint_cylinder_basisVec_add_of_ne
          (Nat.succ_le_iff.1 hk₁l₁) (Nat.succ_le_iff.1 hk₂l₂) hpq
      · intro p hp
        refine hfS1.mono_set ?_
        rw [hS1_eq]
        exact Set.subset_biUnion_of_mem
          (u := fun q : ℕ × ℕ ↦ cylinder (q.2 + 1) (basisVec q.1 + basisVec q.2))
          (Finset.mem_coe.2 hp)
    rw [hsum1, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact (Prod.mk.inj hab).2
    · intro k₁ _ k₂ _ hk₁₂
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨a, b⟩ ha hb
      simp only [Finset.mem_image] at ha hb
      rcases ha with ⟨l₁, _, h1⟩
      rcases hb with ⟨l₂, _, h2⟩
      have ha1 : k₁ = a := (Prod.mk.inj h1).1
      have ha2 : k₂ = a := (Prod.mk.inj h2).1
      exact hk₁₂ (ha1.trans ha2.symm)
  · refine integral_biUnion_finset (Finset.range M)
      (fun _ _ ↦ measurableSet_cylinder _ _) ?_ ?_
    · intro k hk k' hk' hkk'
      exact disjoint_cylinder_basisVec_of_ne (Finset.mem_range.1 hk) (Finset.mem_range.1 hk') hkk'
    · intro k hk
      refine hfS2.mono_set ?_
      exact Set.subset_biUnion_of_mem (u := fun k ↦ cylinder M (basisVec k))
        (Finset.mem_coe.2 hk)

/-- `lintegral` version of the second `\overline{I_M}` splitting for nonnegative `ℝ≥0∞` maps. -/
theorem setLIntegral_compl_originCylinder_eq_sum_cylinder (M : ℕ) (f : DyadicGroup → ℝ≥0∞) :
    ∫⁻ x in (originCylinder M)ᶜ, f x ∂haarMeasure =
      (∑ k ∈ Finset.range (M - 1), ∑ l ∈ Finset.Ico (k + 1) M,
        ∫⁻ x in cylinder (l + 1) (basisVec k + basisVec l), f x ∂haarMeasure) +
      (∑ k ∈ Finset.range M, ∫⁻ x in cylinder M (basisVec k), f x ∂haarMeasure) := by
  let S1 : Set DyadicGroup := ⋃ k ∈ Finset.range (M - 1), ⋃ l ∈ Finset.Ico (k + 1) M,
    cylinder (l + 1) (basisVec k + basisVec l)
  let S2 : Set DyadicGroup := ⋃ k ∈ Finset.range M, cylinder M (basisVec k)
  have hcompl : (originCylinder M)ᶜ = S1 ∪ S2 := compl_originCylinder_eq_biUnion_cylinder M
  have hS2_meas : MeasurableSet S2 :=
    Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_cylinder _ _
  have hdisj12 : Disjoint S1 S2 := by
    refine Set.disjoint_left.2 fun x hx1 hx2 ↦ ?_
    simp only [S1, S2, Set.mem_iUnion, exists_prop] at hx1 hx2
    rcases hx1 with ⟨k, _, l, hl, hxl⟩
    rcases hx2 with ⟨k', hk', hxk'⟩
    have hl_ico := Finset.mem_Ico.1 hl
    exact (disjoint_cylinder_basisVec_add_cylinder_basisVec
      (Nat.succ_le_iff.1 hl_ico.1) hl_ico.2 (Finset.mem_range.1 hk')).le_bot ⟨hxl, hxk'⟩
  rw [hcompl, lintegral_union hS2_meas hdisj12]
  congr 1
  · have hS1_eq : S1 = ⋃ k ∈ Finset.range (M - 1), ⋃ l ∈ Finset.Ico (k + 1) M,
        cylinder (l + 1) (basisVec k + basisVec l) := rfl
    rw [hS1_eq]
    have hsum_k : ∀ k ∈ Finset.range (M - 1),
        ∫⁻ x in ⋃ l ∈ Finset.Ico (k + 1) M, cylinder (l + 1) (basisVec k + basisVec l),
          f x ∂haarMeasure =
        ∑ l ∈ Finset.Ico (k + 1) M,
          ∫⁻ x in cylinder (l + 1) (basisVec k + basisVec l), f x ∂haarMeasure := by
      intro k _
      refine lintegral_biUnion_finset ?_ (fun _ _ ↦ measurableSet_cylinder _ _) f
      intro l₁ hl₁ l₂ hl₂ hl₁₂
      exact disjoint_cylinder_basisVec_add_of_ne
        (Nat.succ_le_iff.1 (Finset.mem_Ico.1 hl₁).1)
        (Nat.succ_le_iff.1 (Finset.mem_Ico.1 hl₂).1) (fun h ↦ hl₁₂ (Prod.mk.inj h).2)
    rw [lintegral_biUnion_finset _ (fun k _ ↦
        Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_cylinder _ _) f]
    · exact Finset.sum_congr rfl hsum_k
    · intro k₁ _ k₂ _ hk₁₂
      refine Set.disjoint_left.2 fun x hx1 hx2 ↦ ?_
      simp only [Set.mem_iUnion, exists_prop] at hx1 hx2
      rcases hx1 with ⟨l₁, hl₁, hx1⟩
      rcases hx2 with ⟨l₂, hl₂, hx2⟩
      exact (disjoint_cylinder_basisVec_add_of_ne
        (Nat.succ_le_iff.1 (Finset.mem_Ico.1 hl₁).1)
        (Nat.succ_le_iff.1 (Finset.mem_Ico.1 hl₂).1) (fun h ↦ hk₁₂ (Prod.mk.inj h).1)).le_bot
        ⟨hx1, hx2⟩
  · refine lintegral_biUnion_finset ?_ (fun _ _ ↦ measurableSet_cylinder _ _) f
    intro k₁ hk₁ k₂ hk₂ hk₁₂
    exact disjoint_cylinder_basisVec_of_ne (Finset.mem_range.1 hk₁) (Finset.mem_range.1 hk₂) hk₁₂

/-- `lintegral` version of the first `\overline{I_M}` splitting for nonnegative `ℝ≥0∞` maps. -/
theorem setLIntegral_compl_originCylinder_eq_sum_diff (M : ℕ) (f : DyadicGroup → ℝ≥0∞) :
    ∫⁻ x in (originCylinder M)ᶜ, f x ∂haarMeasure =
      ∑ i ∈ Finset.range M,
        ∫⁻ x in originCylinder i \ originCylinder (i + 1), f x ∂haarMeasure := by
  rw [compl_originCylinder_eq_biUnion_diff]
  exact lintegral_biUnion_finset
    (fun i _ j _ hij ↦ pairwise_disjoint_originCylinder_sdiff_succ hij)
    (fun i _ ↦ (measurableSet_originCylinder i).diff (measurableSet_originCylinder (i + 1))) f

end MeasureTheory.WalshFourier
