module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Lattice Shift Invariance and Product Ergodicity on `ℤ^d`

Spatial shift actions of `ℤ^d` (`Fin d → ℤ`) on `(Fin d → ℤ) → α`, shift-invariance and
ergodicity predicates, and **product ergodicity** for an ergodic law paired with
`Measure.infinitePi`.

## Main declarations
- `ProbabilityTheory.latticeShift`, `ProbabilityTheory.latticeShiftMeasurableEquiv`,
  `ProbabilityTheory.measurable_latticeShift`, `ProbabilityTheory.prodLatticeShift`,
  `ProbabilityTheory.prodLatticeShiftMeasurableEquiv`: spatial shifts and measurable automorphisms.
- `ProbabilityTheory.IsLatticeShiftInvariant`, `ProbabilityTheory.IsErgodicLatticeShift`,
  `ProbabilityTheory.IsErgodicLatticeShift.ae_const_of_shiftInvariant`,
  `ProbabilityTheory.isErgodicLatticeShift_dirac_const`: invariance, ergodicity, a.e. constancy,
  and Dirac witnesses.
- `ProbabilityTheory.measurePreserving_latticeShift_infinitePi`,
  `ProbabilityTheory.measurePreserving_prodLatticeShift`,
  `ProbabilityTheory.prod_infinitePi_ergodic_zero_one`: shift invariance and product ergodicity.
- `ProbabilityTheory.exists_nontrivial_latticeShift_ergodic_witness`: nontrivial witness on
  `((Fin 1 → ℤ) → ℕ) × ((Fin 1 → ℤ) → Bool)`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Lattice shift action and measurable equivalences -/

section LatticeShift

variable {d : ℕ} {α β : Type*}

/-- Spatial lattice shift by `h : Fin d → ℤ` on `(Fin d → ℤ) → α`. -/
def latticeShift (h : Fin d → ℤ) (f : (Fin d → ℤ) → α) : (Fin d → ℤ) → α := fun x ↦ f (x + h)

/-- Definitional expansion of `ProbabilityTheory.latticeShift`. -/
theorem latticeShift_def (h : Fin d → ℤ) (f : (Fin d → ℤ) → α) :
    latticeShift h f = fun x ↦ f (x + h) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.latticeShift`. -/
@[simp, grind =] theorem latticeShift_apply (h : Fin d → ℤ) (f : (Fin d → ℤ) → α)
    (x : Fin d → ℤ) : latticeShift h f x = f (x + h) := rfl

/-- Shifting by `0` is the identity on `(Fin d → ℤ) → α`. -/
@[simp, grind =] theorem latticeShift_zero (f : (Fin d → ℤ) → α) :
    latticeShift (0 : Fin d → ℤ) f = f := by ext x; simp

/-- Additive shift law `latticeShift (h₁ + h₂) f = latticeShift h₁ (latticeShift h₂ f)`. -/
theorem latticeShift_add (h₁ h₂ : Fin d → ℤ) (f : (Fin d → ℤ) → α) :
    latticeShift (h₁ + h₂) f = latticeShift h₁ (latticeShift h₂ f) := by ext x; simp [add_assoc]

/-- Composing two lattice shifts adds their offsets. -/
@[simp, grind =] theorem latticeShift_latticeShift (h₁ h₂ : Fin d → ℤ) (f : (Fin d → ℤ) → α) :
    latticeShift h₁ (latticeShift h₂ f) = latticeShift (h₁ + h₂) f :=
  (latticeShift_add h₁ h₂ f).symm

/-- Function-level composition law for `ProbabilityTheory.latticeShift`. -/
@[simp, grind =] theorem latticeShift_comp_latticeShift (h₁ h₂ : Fin d → ℤ) :
    latticeShift (α := α) h₁ ∘ latticeShift h₂ = latticeShift (h₁ + h₂) := by
  ext f x; simp [add_assoc]

/-- Spatial lattice shift by `h` is measurable with respect to the product σ-algebra. -/
@[fun_prop] theorem measurable_latticeShift [MeasurableSpace α] (h : Fin d → ℤ) :
    Measurable (latticeShift (α := α) h) := Measurable.of_eval fun x ↦ measurable_pi_apply (x + h)

/-- Measurable automorphism of `(Fin d → ℤ) → α` given by `latticeShift h`. -/
def latticeShiftMeasurableEquiv [MeasurableSpace α] (h : Fin d → ℤ) :
    ((Fin d → ℤ) → α) ≃ᵐ ((Fin d → ℤ) → α) where
  toFun := latticeShift h; invFun := latticeShift (-h)
  left_inv f := by simp
  right_inv f := by simp
  measurable_toFun := measurable_latticeShift h; measurable_invFun := measurable_latticeShift (-h)

/-- Forward evaluation of `ProbabilityTheory.latticeShiftMeasurableEquiv`. -/
@[simp, grind =] theorem latticeShiftMeasurableEquiv_apply [MeasurableSpace α] (h : Fin d → ℤ)
    (f : (Fin d → ℤ) → α) : latticeShiftMeasurableEquiv h f = latticeShift h f := rfl

/-- Inverse evaluation of `ProbabilityTheory.latticeShiftMeasurableEquiv`. -/
@[simp, grind =] theorem latticeShiftMeasurableEquiv_symm_apply [MeasurableSpace α] (h : Fin d → ℤ)
    (f : (Fin d → ℤ) → α) : (latticeShiftMeasurableEquiv h).symm f = latticeShift (-h) f := rfl

/-- Diagonal spatial lattice shift by `h` on `((Fin d → ℤ) → α) × ((Fin d → ℤ) → β)`. -/
def prodLatticeShift (h : Fin d → ℤ) (q : ((Fin d → ℤ) → α) × ((Fin d → ℤ) → β)) :
    ((Fin d → ℤ) → α) × ((Fin d → ℤ) → β) := (latticeShift h q.1, latticeShift h q.2)

/-- Definitional expansion of `ProbabilityTheory.prodLatticeShift`. -/
theorem prodLatticeShift_def (h : Fin d → ℤ) (q : ((Fin d → ℤ) → α) × ((Fin d → ℤ) → β)) :
    prodLatticeShift h q = (latticeShift h q.1, latticeShift h q.2) := rfl

/-- Componentwise evaluation of `ProbabilityTheory.prodLatticeShift`. -/
@[simp, grind =] theorem prodLatticeShift_apply (h : Fin d → ℤ) (f : (Fin d → ℤ) → α)
    (g : (Fin d → ℤ) → β) : prodLatticeShift h (f, g) = (latticeShift h f, latticeShift h g) := rfl

/-- Shifting a product configuration by `0` is the identity. -/
@[simp, grind =] theorem prodLatticeShift_zero (q : ((Fin d → ℤ) → α) × ((Fin d → ℤ) → β)) :
    prodLatticeShift (0 : Fin d → ℤ) q = q := by rcases q with ⟨f, g⟩; simp

/-- Composing two diagonal product shifts adds their offsets. -/
@[simp, grind =] theorem prodLatticeShift_prodLatticeShift (h₁ h₂ : Fin d → ℤ)
    (q : ((Fin d → ℤ) → α) × ((Fin d → ℤ) → β)) :
    prodLatticeShift h₁ (prodLatticeShift h₂ q) = prodLatticeShift (h₁ + h₂) q := by
  rcases q with ⟨f, g⟩; simp [prodLatticeShift]

/-- Diagonal spatial lattice shift on a product configuration space is measurable. -/
@[fun_prop] theorem measurable_prodLatticeShift [MeasurableSpace α] [MeasurableSpace β]
    (h : Fin d → ℤ) : Measurable (prodLatticeShift (α := α) (β := β) h) :=
  ((measurable_latticeShift h).comp measurable_fst).prodMk
    ((measurable_latticeShift h).comp measurable_snd)

/-- Measurable automorphism of `((Fin d → ℤ) → α) × ((Fin d → ℤ) → β)` via `prodLatticeShift`. -/
def prodLatticeShiftMeasurableEquiv [MeasurableSpace α] [MeasurableSpace β] (h : Fin d → ℤ) :
    (((Fin d → ℤ) → α) × ((Fin d → ℤ) → β)) ≃ᵐ (((Fin d → ℤ) → α) × ((Fin d → ℤ) → β)) where
  toFun := prodLatticeShift h; invFun := prodLatticeShift (-h)
  left_inv q := by rw [prodLatticeShift_prodLatticeShift, neg_add_cancel, prodLatticeShift_zero]
  right_inv q := by rw [prodLatticeShift_prodLatticeShift, add_neg_cancel, prodLatticeShift_zero]
  measurable_toFun := measurable_prodLatticeShift h
  measurable_invFun := measurable_prodLatticeShift (-h)

/-- Forward evaluation of `ProbabilityTheory.prodLatticeShiftMeasurableEquiv`. -/
@[simp, grind =] theorem prodLatticeShiftMeasurableEquiv_apply [MeasurableSpace α]
    [MeasurableSpace β] (h : Fin d → ℤ) (q : ((Fin d → ℤ) → α) × ((Fin d → ℤ) → β)) :
    prodLatticeShiftMeasurableEquiv h q = prodLatticeShift h q := rfl

/-- Inverse evaluation of `ProbabilityTheory.prodLatticeShiftMeasurableEquiv`. -/
@[simp, grind =] theorem prodLatticeShiftMeasurableEquiv_symm_apply [MeasurableSpace α]
    [MeasurableSpace β] (h : Fin d → ℤ) (q : ((Fin d → ℤ) → α) × ((Fin d → ℤ) → β)) :
    (prodLatticeShiftMeasurableEquiv h).symm q = prodLatticeShift (-h) q := rfl

end LatticeShift

/-! ### 2. Shift invariance and ergodicity predicates -/

section InvarianceAndErgodicity

/-- A measure `ν` on `(Fin d → ℤ) → α` is `ℤ^d`-shift-invariant if every `latticeShift h`
preserves `ν`. -/
def IsLatticeShiftInvariant (d : ℕ) {α : Type*} [MeasurableSpace α]
    (ν : Measure ((Fin d → ℤ) → α)) : Prop :=
  ∀ h : Fin d → ℤ, MeasurePreserving (latticeShift h) ν ν

/-- Definitional expansion of `ProbabilityTheory.IsLatticeShiftInvariant`. -/
theorem isLatticeShiftInvariant_def (d : ℕ) {α : Type*} [MeasurableSpace α]
    (ν : Measure ((Fin d → ℤ) → α)) : IsLatticeShiftInvariant d ν =
      ∀ h : Fin d → ℤ, MeasurePreserving (latticeShift h) ν ν := rfl

/-- Logical characterization of `ProbabilityTheory.IsLatticeShiftInvariant`. -/
@[simp, grind =] theorem isLatticeShiftInvariant_iff (d : ℕ) {α : Type*} [MeasurableSpace α]
    {ν : Measure ((Fin d → ℤ) → α)} : IsLatticeShiftInvariant d ν ↔
      ∀ h : Fin d → ℤ, MeasurePreserving (latticeShift h) ν ν := Iff.rfl

/-- A measure `ν` on `(Fin d → ℤ) → α` is ergodic under `ℤ^d` shifts if it is a shift-invariant
probability measure whose measurable shift-invariant sets all have measure `0` or `1`. -/
def IsErgodicLatticeShift (d : ℕ) {α : Type*} [MeasurableSpace α]
    (ν : Measure ((Fin d → ℤ) → α)) : Prop :=
  IsProbabilityMeasure ν ∧ IsLatticeShiftInvariant d ν ∧
    ∀ s : Set ((Fin d → ℤ) → α), MeasurableSet s →
      (∀ h : Fin d → ℤ, latticeShift h ⁻¹' s = s) → ν s = 0 ∨ ν s = 1

/-- Definitional expansion of `ProbabilityTheory.IsErgodicLatticeShift`. -/
theorem isErgodicLatticeShift_def (d : ℕ) {α : Type*} [MeasurableSpace α]
    (ν : Measure ((Fin d → ℤ) → α)) : IsErgodicLatticeShift d ν =
      (IsProbabilityMeasure ν ∧ IsLatticeShiftInvariant d ν ∧
        ∀ s : Set ((Fin d → ℤ) → α), MeasurableSet s →
          (∀ h : Fin d → ℤ, latticeShift h ⁻¹' s = s) → ν s = 0 ∨ ν s = 1) := rfl

/-- Logical characterization of `ProbabilityTheory.IsErgodicLatticeShift`. -/
@[simp, grind =] theorem isErgodicLatticeShift_iff (d : ℕ) {α : Type*} [MeasurableSpace α]
    {ν : Measure ((Fin d → ℤ) → α)} : IsErgodicLatticeShift d ν ↔
      IsProbabilityMeasure ν ∧ IsLatticeShiftInvariant d ν ∧
        ∀ s : Set ((Fin d → ℤ) → α), MeasurableSet s →
          (∀ h : Fin d → ℤ, latticeShift h ⁻¹' s = s) → ν s = 0 ∨ ν s = 1 := Iff.rfl

section
variable {d : ℕ} {α : Type*} [MeasurableSpace α]

/-- Every lattice-shift-ergodic measure is a probability measure. -/
theorem IsErgodicLatticeShift.isProbabilityMeasure {ν : Measure ((Fin d → ℤ) → α)}
    (hν : IsErgodicLatticeShift d ν) : IsProbabilityMeasure ν := hν.1

/-- Every lattice-shift-ergodic measure is lattice-shift-invariant. -/
theorem IsErgodicLatticeShift.isLatticeShiftInvariant {ν : Measure ((Fin d → ℤ) → α)}
    (hν : IsErgodicLatticeShift d ν) : IsLatticeShiftInvariant d ν := hν.2.1

/-- Any measurable shift-invariant set has measure `0` or `1` under an ergodic law. -/
theorem IsErgodicLatticeShift.measure_eq_zero_or_one {ν : Measure ((Fin d → ℤ) → α)}
    (hν : IsErgodicLatticeShift d ν) {s : Set ((Fin d → ℤ) → α)} (hs : MeasurableSet s)
    (hinv : ∀ h : Fin d → ℤ, latticeShift h ⁻¹' s = s) : ν s = 0 ∨ ν s = 1 := hν.2.2 s hs hinv

/-- Every measurable shift-invariant real function under an ergodic `ℤ^d` probability law is
almost everywhere equal to a constant. -/
theorem IsErgodicLatticeShift.ae_const_of_shiftInvariant {ν : Measure ((Fin d → ℤ) → α)}
    (hν : IsErgodicLatticeShift d ν) {g : ((Fin d → ℤ) → α) → ℝ} (hg : Measurable g)
    (hinv : ∀ h : Fin d → ℤ, ∀ f, g (latticeShift h f) = g f) :
    ∃ c : ℝ, ∀ᵐ f ∂ν, g f = c := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let A : ℚ → Set ((Fin d → ℤ) → α) := fun r ↦ {f | (r : ℝ) ≤ g f}
  have hA_m (r : ℚ) : MeasurableSet (A r) := hg measurableSet_Ici
  have hA_01 (r : ℚ) : ν (A r) = 0 ∨ ν (A r) = 1 :=
    hν.measure_eq_zero_or_one (hA_m r) fun h ↦ by ext f; simp [A, hinv h f]
  have hA_anti {r s : ℚ} (hrs : (r : ℝ) ≤ s) : ν (A s) ≤ ν (A r) :=
    measure_mono fun f hf ↦ le_trans hrs hf
  let S : Set ℝ := {x : ℝ | ∃ r : ℚ, (r : ℝ) = x ∧ ν (A r) = 1}
  have hS_ne : S.Nonempty := by
    have hU : (⋃ k : ℤ, A (k : ℚ)) = Set.univ := by
      ext f; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A, Set.mem_ofPred_eq]
      obtain ⟨k, hk⟩ := exists_int_lt (g f); exact ⟨k, by exact_mod_cast hk.le⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, ν (A (k : ℚ)) ≠ 0 := by
      by_contra hcon; push Not at hcon
      have h0 := measure_iUnion_null hcon; rw [hU, measure_univ] at h0; exact one_ne_zero h0
    exact ⟨((k : ℚ) : ℝ), k, rfl, (hA_01 (k : ℚ)).resolve_left hk⟩
  have hS_bdd : BddAbove S := by
    have h_ten : Filter.Tendsto (fun n : ℕ ↦ ν (A (n : ℚ))) Filter.atTop (nhds 0) := by
      have h_eq : (⋂ n : ℕ, A (n : ℚ)) = ∅ := by
        ext f; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, A,
          Set.mem_ofPred_eq, not_le]
        obtain ⟨n, hn⟩ := exists_nat_gt (g f); exact ⟨n, by exact_mod_cast hn⟩
      rw [← show ν (⋂ n : ℕ, A (n : ℚ)) = 0 by rw [h_eq, measure_empty]]
      exact tendsto_measure_iInter_atTop (fun n ↦ (hA_m n).nullMeasurableSet)
        (fun m n hmn ↦ fun f (hf : ((n : ℚ) : ℝ) ≤ g f) ↦ le_trans (by exact_mod_cast hmn) hf)
        ⟨0, measure_ne_top ν _⟩
    obtain ⟨N, hN⟩ := (h_ten.eventually (Iio_mem_nhds one_pos)).exists
    have hN0 : ν (A (N : ℚ)) = 0 := (hA_01 N).resolve_right hN.ne
    refine ⟨(N : ℝ), ?_⟩; rintro x ⟨r, rfl, hr⟩; by_contra hgt; push Not at hgt
    have hle := hA_anti (r := (N : ℚ)) (s := r) (by simpa using hgt.le)
    rw [hr, hN0] at hle; exact one_ne_zero (le_antisymm hle zero_le)
  let c : ℝ := sSup S
  have h_le : ∀ᵐ f ∂ν, g f ≤ c := by
    rw [ae_iff]; refine measure_mono_null (fun f hf ↦ ?_) (measure_iUnion_null fun r :
      {q : ℚ // c < (q : ℝ)} ↦ (hA_01 r.val).resolve_right fun h1 ↦
        r.property.not_ge (le_csSup hS_bdd ⟨r.val, rfl, h1⟩))
    obtain ⟨q, hcq, hqf⟩ := exists_rat_btwn (by simpa [not_le] using hf)
    exact Set.mem_iUnion.mpr ⟨⟨q, hcq⟩, hqf.le⟩
  have h_ge : ∀ᵐ f ∂ν, c ≤ g f := by
    rw [ae_iff]; refine measure_mono_null (fun f hf ↦ ?_) (measure_iUnion_null fun r :
      {q : ℚ // (q : ℝ) < c} ↦ by
        obtain ⟨_, ⟨q, rfl, hq⟩, hrx⟩ := exists_lt_of_lt_csSup hS_ne r.property
        have hle := hA_anti hrx.le; rw [hq] at hle
        have hr1 : ν (A r.val) = 1 := (hA_01 r.val).resolve_left fun h0 ↦ by
          rw [h0] at hle; exact one_ne_zero (le_antisymm hle zero_le)
        rw [measure_compl (hA_m r.val) (measure_ne_top ν _), hr1, measure_univ, tsub_self])
    obtain ⟨q, hfq, hqc⟩ := exists_rat_btwn (by simpa [not_le] using hf)
    exact Set.mem_iUnion.mpr ⟨⟨q, hqc⟩, by simpa [A] using hfq⟩
  exact ⟨c, (h_le.and h_ge).mono fun _ ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩
end

/-- A Dirac measure supported on a constant configuration `fun _ ↦ a` is ergodic under the
`ℤ^d` lattice shift. -/
theorem isErgodicLatticeShift_dirac_const (d : ℕ) {α : Type*} [MeasurableSpace α] (a : α) :
    IsErgodicLatticeShift d (Measure.dirac (fun _ : Fin d → ℤ ↦ a)) := by
  refine ⟨inferInstance, fun h ↦ ⟨measurable_latticeShift h, ?_⟩, fun s hs _ ↦ ?_⟩
  · rw [Measure.map_dirac' (measurable_latticeShift h)]; rfl
  · by_cases ha : (fun _ : Fin d → ℤ ↦ a) ∈ s <;> simp [Measure.dirac_apply' _ hs, ha]

/-- A homogeneous infinite product measure `Measure.infinitePi (fun _ : Fin d → ℤ ↦ ρ)` of a
probability measure `ρ` is `ℤ^d`-shift-invariant. -/
theorem measurePreserving_latticeShift_infinitePi {d : ℕ} {β : Type*} [MeasurableSpace β]
    (ρ : Measure β) [IsProbabilityMeasure ρ] :
    IsLatticeShiftInvariant d (Measure.infinitePi (fun _ : Fin d → ℤ ↦ ρ)) := fun h ↦
  ⟨measurable_latticeShift h, Measure.map_infinitePi_infinitePi_of_inj (add_left_injective h)⟩

/-- If `ν` and `μ` are `ℤ^d`-shift-invariant and s-finite, `prodLatticeShift h` preserves
`ν.prod μ`. -/
theorem measurePreserving_prodLatticeShift {d : ℕ} {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ν : Measure ((Fin d → ℤ) → α)} {μ : Measure ((Fin d → ℤ) → β)}
    [SFinite ν] [SFinite μ]
    (hν : IsLatticeShiftInvariant d ν) (hμ : IsLatticeShiftInvariant d μ) (h : Fin d → ℤ) :
    MeasurePreserving (prodLatticeShift (α := α) (β := β) h) (ν.prod μ) (ν.prod μ) :=
  (hν h).prod (hμ h)

end InvarianceAndErgodicity

/-! ### 3. Product ergodicity for an ergodic law times an i.i.d. infinite product -/

section ProductErgodicity

private lemma lattice_translate_disjoint {d : ℕ} [NeZero d] (K : Finset (Fin d → ℤ)) :
    ∃ R : ℕ, 0 < R ∧ Pairwise fun i j : ℕ ↦
      Disjoint (K.image (· + Pi.single (0 : Fin d) ((i * R : ℕ) : ℤ)))
               (K.image (· + Pi.single (0 : Fin d) ((j * R : ℕ) : ℤ))) := by
  classical
  let M := K.sup fun x ↦ (x 0).natAbs; let R := 2 * M + 1
  refine ⟨R, Nat.succ_pos _, fun i j hij ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz₁; obtain ⟨y, hy, hyz⟩ := Finset.mem_image.mp hz₂
  have hxM : (x 0).natAbs ≤ M := Finset.le_sup (f := fun u ↦ (u 0).natAbs) hx
  have hyM : (y 0).natAbs ≤ M := Finset.le_sup (f := fun u ↦ (u 0).natAbs) hy
  have h0 := congrFun hyz 0; simp only [Pi.add_apply, Pi.single_apply, ite_true] at h0
  have hdiff : (((i * R : ℕ) : ℤ) - ((j * R : ℕ) : ℤ)).natAbs < R := by
    rw [show ((i * R : ℕ) : ℤ) - ((j * R : ℕ) : ℤ) = y 0 - x 0 by linarith]
    have := Int.natAbs_sub_le (y 0) (x 0); omega
  have hmul : (((i * R : ℕ) : ℤ) - ((j * R : ℕ) : ℤ)).natAbs = ((i : ℤ) - (j : ℤ)).natAbs * R := by
    push_cast; rw [← sub_mul, Int.natAbs_mul, Int.natAbs_natCast]
  have : (i : ℤ) ≠ (j : ℤ) := by exact_mod_cast hij
  rw [hmul] at hdiff; have := Nat.le_mul_of_pos_left R (show 1 ≤ ((i : ℤ) - j).natAbs by omega)
  omega

private lemma cauchy_schwarz_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u v : Ω → ℝ} (hu : Integrable (fun ω ↦ u ω ^ 2) P) (hv : Integrable (fun ω ↦ v ω ^ 2) P)
    (huv : Integrable (fun ω ↦ u ω * v ω) P) :
    (∫ ω, u ω * v ω ∂P) ^ 2 ≤ (∫ ω, u ω ^ 2 ∂P) * (∫ ω, v ω ^ 2 ∂P) := by
  let A := ∫ ω, u ω ^ 2 ∂P; let B := ∫ ω, u ω * v ω ∂P; let C := ∫ ω, v ω ^ 2 ∂P
  have hpoly (t : ℝ) : 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    have hnn : 0 ≤ ∫ ω, (t * u ω - v ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have h1 : Integrable (fun ω ↦ t ^ 2 * u ω ^ 2 - 2 * t * (u ω * v ω)) P :=
      (hu.const_mul _).sub (huv.const_mul _)
    rw [show (fun ω ↦ (t * u ω - v ω) ^ 2) = fun ω ↦
        (t ^ 2 * u ω ^ 2 - 2 * t * (u ω * v ω)) + v ω ^ 2 by ext ω; ring,
      integral_add h1 hv, integral_sub (hu.const_mul _) (huv.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hB; have := hpoly ((C + 1) / (2 * B))
      have : A * ((C + 1) / (2 * B)) ^ 2 - 2 * B * ((C + 1) / (2 * B)) + C = -1 := by
        rw [hA0]; field_simp; ring
      linarith
    change B ^ 2 ≤ A * C; rw [hA0, hB0]; norm_num
  · have hA_pos : 0 < A := lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) (Ne.symm hA0)
    have hmin := hpoly (B / A)
    have hc : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by field_simp; ring
    rw [hc, div_nonneg_iff] at hmin; change B ^ 2 ≤ A * C
    rcases hmin with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

private lemma integrable_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  Integrable.of_mem_Icc (-C) C hf.aemeasurable (Filter.Eventually.of_forall fun ω ↦
    abs_le.mp (hC ω))

private lemma integrable_mul_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hf_bd : ∀ ω, |f ω| ≤ C₁) (hg_bd : ∀ ω, |g ω| ≤ C₂) :
    Integrable (fun ω ↦ f ω * g ω) P :=
  integrable_of_abs_le (hf.mul hg) (C := C₁ * C₂) fun ω ↦ by
    rw [abs_mul]; exact mul_le_mul (hf_bd ω) (hg_bd ω) (abs_nonneg _) hC₁

private lemma abs_ind_le {Ω : Type*} (s : Set Ω) (ω : Ω) :
    |s.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by by_cases h : ω ∈ s <;> simp [h]

private lemma abs_ind_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Set Ω) (ω : Ω) :
    |s.indicator (fun _ ↦ (1 : ℝ)) ω - P.real s| ≤ 1 := by
  rw [abs_le]; have h01 : 0 ≤ P.real s ∧ P.real s ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  by_cases h : ω ∈ s <;> simp [h] <;> linarith

private lemma integrable_ind {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {s : Set Ω} (hs : MeasurableSet s) : Integrable (s.indicator fun _ ↦ (1 : ℝ)) P :=
  integrable_of_abs_le ((measurable_const (a := (1 : ℝ))).indicator hs) (abs_ind_le s)

private lemma integral_ind_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) (a : ℝ) :
    ∫ ω, (s.indicator (fun _ ↦ (1 : ℝ)) ω - a) ∂P = P.real s - a := by
  rw [integral_sub (integrable_ind hs) (integrable_const _), integral_indicator_const (1 : ℝ) hs,
    smul_eq_mul, mul_one, integral_const,
    show P.real Set.univ = 1 by rw [measureReal_def, measure_univ, ENNReal.toReal_one], one_smul]

private lemma cylinder_disjoint_integral_mul_eq_zero {d : ℕ} {β : Type*} [MeasurableSpace β]
    (ρ : Measure β) [IsProbabilityMeasure ρ] {K : Finset (Fin d → ℤ)} {B₀ : Set (K → β)}
    (hB₀ : MeasurableSet B₀) (h₁ h₂ : Fin d → ℤ)
    (hdisj : Disjoint (K.image (· + h₁)) (K.image (· + h₂))) :
    let μ := Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ
    let B : Set ((Fin d → ℤ) → β) := (K.restrict (π := fun _ ↦ β)) ⁻¹' B₀
    let η : ((Fin d → ℤ) → β) → ℝ := fun g ↦ B.indicator (fun _ ↦ (1 : ℝ)) g - μ.real B
    ∫ g, (η (latticeShift h₁ g)) * (η (latticeShift h₂ g)) ∂μ = 0 := by
  classical
  intro μ B η; have hB : MeasurableSet B := hB₀.preimage (Finset.measurable_restrict K)
  let Z : (Fin d → ℤ) → ((Fin d → ℤ) → β) → β := fun i g ↦ g i
  let S₁ : Set (Fin d → ℤ) := ↑(K.image (· + h₁)); let S₂ : Set (Fin d → ℤ) := ↑(K.image (· + h₂))
  have hφ_block (h : Fin d → ℤ) (S : Set (Fin d → ℤ)) (hsub : ∀ x ∈ K, x + h ∈ S) :
      @Measurable _ ℝ (TauCeti.Probability.blockSigma Z S) _ (fun g ↦ η (latticeShift h g)) := by
    have h_res : @Measurable _ (K → β) (TauCeti.Probability.blockSigma Z S) _
        (fun g ↦ K.restrict (latticeShift h g)) :=
      (@measurable_pi_iff _ _ _ (TauCeti.Probability.blockSigma Z S) _ _).mpr fun x ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (hsub x.val x.property)
    rw [show (fun g ↦ η (latticeShift h g)) =
        (fun y : K → β ↦ B₀.indicator (fun _ ↦ (1 : ℝ)) y - μ.real B) ∘
          (fun g ↦ K.restrict (latticeShift h g)) by
        ext g; simp only [Function.comp_apply, η, B, Set.indicator_apply, Set.mem_preimage]]
    exact (((measurable_const (a := (1 : ℝ))).indicator hB₀).sub measurable_const).comp h_res
  have hind : IndepFun (fun g ↦ η (latticeShift h₁ g)) (fun g ↦ η (latticeShift h₂ g)) μ :=
    TauCeti.Probability.indepFun_of_measurable_blockSigma
      ((TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ ρ).precomp
        (g := (Subtype.val : ↥(S₁ ∪ S₂) → Fin d → ℤ)) Subtype.val_injective)
      (fun (i : Fin d → ℤ) (_ : i ∈ S₁ ∪ S₂) ↦ measurable_pi_apply i)
      (Finset.disjoint_coe.mpr hdisj)
      (hφ_block h₁ S₁ fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      (hφ_block h₂ S₂ fun x hx ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  have hη_m : Measurable η := ((measurable_const (a := (1 : ℝ))).indicator hB).sub measurable_const
  rw [hind.integral_fun_mul_eq_mul_integral
      (hη_m.comp (measurable_latticeShift h₁)).aestronglyMeasurable
      (hη_m.comp (measurable_latticeShift h₂)).aestronglyMeasurable,
    show ∫ g, η (latticeShift h₁ g) ∂μ = 0 by
      change ∫ g, η (latticeShiftMeasurableEquiv h₁ g) ∂(Measure.infinitePi fun _ ↦ ρ) = 0
      rw [(measurePreserving_latticeShift_infinitePi ρ h₁).integral_comp'
          (f := latticeShiftMeasurableEquiv h₁) η,
        integral_ind_sub_const hB (μ.real B), sub_self], zero_mul]

private lemma restrict_prod_rectangle_eq_smul {d : ℕ} [NeZero d] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {ν : Measure ((Fin d → ℤ) → α)}
    (hν : IsLatticeShiftInvariant d ν) [IsProbabilityMeasure ν]
    (ρ : Measure β) [IsProbabilityMeasure ρ]
    {E : Set (((Fin d → ℤ) → α) × ((Fin d → ℤ) → β))} (hE : MeasurableSet E)
    (hE_inv : ∀ h : Fin d → ℤ, prodLatticeShift h ⁻¹' E = E)
    (hp_ae : ∀ᵐ f ∂ν, (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ).real (Prod.mk f ⁻¹' E) =
      (ν.prod (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ)).real E)
    {A : Set ((Fin d → ℤ) → α)} (hA : MeasurableSet A)
    {K : Finset (Fin d → ℤ)} {B₀ : Set (K → β)} (hB₀ : MeasurableSet B₀) :
    let μ := Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ; let P := ν.prod μ
    (P.restrict E) (A ×ˢ ((K.restrict (π := fun _ ↦ β)) ⁻¹' B₀)) =
      ENNReal.ofReal (P.real E) * P (A ×ˢ ((K.restrict (π := fun _ ↦ β)) ⁻¹' B₀)) := by
  classical
  intro μ P; let c : ℝ := P.real E
  let B : Set ((Fin d → ℤ) → β) := (K.restrict (π := fun _ ↦ β)) ⁻¹' B₀
  have hB : MeasurableSet B := hB₀.preimage (Finset.measurable_restrict K)
  let indA := A.indicator (fun _ ↦ (1 : ℝ)); let indB := B.indicator (fun _ ↦ (1 : ℝ))
  let φ := fun q ↦ E.indicator (fun _ ↦ (1 : ℝ)) q - c
  let ψ := fun q : ((Fin d → ℤ) → α) × ((Fin d → ℤ) → β) ↦ indA q.1 * (indB q.2 - μ.real B)
  have hφ_m : Measurable φ := ((measurable_const (a := (1 : ℝ))).indicator hE).sub measurable_const
  have hφ_bd : ∀ q, |φ q| ≤ 2 := fun q ↦ by
    have h2 : |c| ≤ 1 := by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    linarith [abs_sub (E.indicator (fun _ ↦ (1 : ℝ)) q) c, abs_ind_le E q]
  have hA_m : Measurable fun q : ((Fin d → ℤ) → α) × ((Fin d → ℤ) → β) ↦ indA q.1 :=
    ((measurable_const (a := (1 : ℝ))).indicator hA).comp measurable_fst
  have hψ_m : Measurable ψ := hA_m.mul
    ((((measurable_const (a := (1 : ℝ))).indicator hB).comp measurable_snd).sub measurable_const)
  have hψ_bd : ∀ q, |ψ q| ≤ 1 := fun q ↦ by
    simpa only [ψ, abs_mul, one_mul] using mul_le_mul (abs_ind_le A q.1) (abs_ind_sub_le B q.2)
      (abs_nonneg _) zero_le_one
  have hφψ_zero : ∫ q, φ q * ψ q ∂P = 0 := by
    have hφ_shift (h : Fin d → ℤ) (q : ((Fin d → ℤ) → α) × ((Fin d → ℤ) → β)) :
        φ (prodLatticeShift h q) = φ q := by
      have heq := congrArg (fun S ↦ q ∈ S) (hE_inv h)
      simp only [Set.mem_preimage] at heq; simp only [φ, Set.indicator_apply, heq]
    have hφ_sq : Integrable (fun q ↦ φ q ^ 2) P :=
      integrable_of_abs_le (hφ_m.pow_const 2) (C := 4) fun q ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; nlinarith [hφ_bd q, abs_nonneg (φ q)]
    obtain ⟨R, _, hdisj⟩ := lattice_translate_disjoint K
    let h : ℕ → Fin d → ℤ := fun j ↦ Pi.single (0 : Fin d) ((j * R : ℕ) : ℤ)
    let ψj := fun j q ↦ ψ (prodLatticeShift (h j) q)
    have hψj_m (j : ℕ) : Measurable (ψj j) := hψ_m.comp (measurable_prodLatticeShift (h j))
    have hint (i j : ℕ) : Integrable (fun q ↦ ψj i q * ψj j q) P :=
      integrable_mul_of_abs_le (hψj_m i) (hψj_m j) zero_le_one (fun _ ↦ hψ_bd _) (fun _ ↦ hψ_bd _)
    have h_sh (j : ℕ) : ∫ q, φ q * ψj j q ∂P = ∫ q, φ q * ψ q ∂P := by
      rw [show (fun q ↦ φ q * ψj j q) = fun q ↦ (fun r ↦ φ r * ψ r) (prodLatticeShift (h j) q) by
        ext q; simp [ψj, hφ_shift (h j) q]]
      exact (measurePreserving_prodLatticeShift hν
        (measurePreserving_latticeShift_infinitePi ρ) (h j)).integral_comp'
        (f := prodLatticeShiftMeasurableEquiv (h j)) (fun r ↦ φ r * ψ r)
    have h_off {i j : ℕ} (hij : i ≠ j) : ∫ q, ψj i q * ψj j q ∂P = 0 := by
      rw [integral_prod _ (hint i j)]
      have h_in (f : (Fin d → ℤ) → α) : ∫ g, ψj i (f, g) * ψj j (f, g) ∂μ = 0 := by
        rw [show (fun g ↦ ψj i (f, g) * ψj j (f, g)) = fun g ↦ (indA (latticeShift (h i) f) *
              indA (latticeShift (h j) f)) * ((indB (latticeShift (h i) g) - μ.real B) *
              (indB (latticeShift (h j) g) - μ.real B)) by
            ext g; simp only [ψj, ψ, prodLatticeShift_apply]; ring, integral_const_mul,
          cylinder_disjoint_integral_mul_eq_zero ρ hB₀ (h i) (h j) (hdisj hij), mul_zero]
      simp [h_in]
    have h_sq (n : ℕ) : ∫ q, (∑ j ∈ Finset.range n, ψj j q) ^ 2 ∂P ≤ n := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
      calc ∑ i ∈ Finset.range n, ∫ q, ∑ j ∈ Finset.range n, ψj i q * ψj j q ∂P
          = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∫ q, ψj i q * ψj j q ∂P :=
            Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j
        _ = ∑ i ∈ Finset.range n, ∫ q, ψj i q * ψj i q ∂P := Finset.sum_congr rfl fun i hi ↦
            Finset.sum_eq_single i (fun j _ hij ↦ h_off hij.symm) (fun hi' ↦ (hi' hi).elim)
        _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
            (integral_mono (hint i i) (integrable_const _) fun q ↦ (le_abs_self _).trans <| by
              simpa only [abs_mul, one_mul] using
                mul_le_mul (hψ_bd _) (hψ_bd _) (abs_nonneg _) zero_le_one).trans (by simp)
        _ = n := by simp
    have h_cs (n : ℕ) : (n : ℝ) ^ 2 * (∫ q, φ q * ψ q ∂P) ^ 2 ≤ (∫ q, φ q ^ 2 ∂P) * (n : ℝ) := by
      let S := fun q ↦ ∑ j ∈ Finset.range n, ψj j q
      have hS_m : Measurable S := Finset.measurable_sum _ fun j _ ↦ hψj_m j
      have hS_bd : ∀ q, |S q| ≤ n := fun q ↦ (Finset.abs_sum_le_sum_abs _ _).trans <| by
        simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) ↦
          hψ_bd (prodLatticeShift (h j) q)
      have hS_sq : Integrable (fun q ↦ S q ^ 2) P :=
        integrable_of_abs_le (hS_m.pow_const 2) (C := (n : ℝ) ^ 2) fun q ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact sq_le_sq' (by linarith [hS_bd q, abs_nonneg (S q)]) (hS_bd q)
      have h_sum : ∫ q, φ q * S q ∂P = (n : ℝ) * ∫ q, φ q * ψ q ∂P := by
        rw [show (fun q ↦ φ q * S q) = fun q ↦ ∑ j ∈ Finset.range n, φ q * ψj j q by
            ext q; simp [S, Finset.mul_sum],
          integral_finsetSum (f := fun j q ↦ φ q * ψj j q) _ fun j _ ↦
            integrable_mul_of_abs_le hφ_m (hψj_m j) zero_le_two hφ_bd (fun _ ↦ hψ_bd _)]
        simp_rw [h_sh]; simp [Finset.sum_const, nsmul_eq_mul]
      have hineq := cauchy_schwarz_sq hφ_sq hS_sq
        (integrable_mul_of_abs_le hφ_m hS_m zero_le_two hφ_bd hS_bd)
      rw [h_sum, mul_pow] at hineq
      exact hineq.trans (mul_le_mul_of_nonneg_left (h_sq n) (integral_nonneg fun _ ↦ sq_nonneg _))
    by_contra hnz; have hpos : 0 < (∫ q, φ q * ψ q ∂P) ^ 2 := sq_pos_of_ne_zero hnz
    obtain ⟨n, hn⟩ := exists_nat_gt ((∫ q, φ q ^ 2 ∂P) / (∫ q, φ q * ψ q ∂P) ^ 2)
    have hn_pos : (0 : ℝ) < n :=
      lt_of_le_of_lt (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hpos.le) hn
    have hm := mul_lt_mul_of_pos_right hn hpos; rw [div_mul_cancel₀ _ hpos.ne'] at hm
    have hm2 := mul_lt_mul_of_pos_right hm hn_pos; linarith [h_cs n]
  have hφ_fib : ∀ᵐ f ∂ν, ∫ g, φ (f, g) ∂μ = 0 := by
    filter_upwards [hp_ae] with f hf
    rw [show (fun g ↦ φ (f, g)) = fun g ↦ (Prod.mk f ⁻¹' E).indicator (fun _ ↦ (1 : ℝ)) g - c by
        ext g; simp [φ, Set.indicator_apply],
      integral_ind_sub_const (measurable_prodMk_left hE) c, sub_eq_zero]
    exact hf
  have h_int2 : Integrable (fun q ↦ φ q * (indA q.1 * μ.real B)) P :=
    integrable_mul_of_abs_le hφ_m (hA_m.mul measurable_const) zero_le_two hφ_bd fun q ↦ by
      have h2 : |μ.real B| ≤ 1 := by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
      rw [abs_mul]; simpa only [one_mul] using
        mul_le_mul (abs_ind_le A q.1) h2 (abs_nonneg _) zero_le_one
  have h_ae0 : ∀ᵐ f ∂ν, ∫ g, φ (f, g) * (indA f * μ.real B) ∂μ = 0 := by
    filter_upwards [hφ_fib] with f hf; rw [integral_mul_const, hf, zero_mul]
  have h_rect : ∫ q, φ q * (indA q.1 * indB q.2) ∂P = 0 := by
    rw [show (fun q ↦ φ q * (indA q.1 * indB q.2)) =
          fun q ↦ φ q * ψ q + φ q * (indA q.1 * μ.real B) by ext q; simp only [ψ]; ring,
      integral_add (integrable_mul_of_abs_le hφ_m hψ_m zero_le_two hφ_bd hψ_bd) h_int2, hφψ_zero,
      integral_prod _ h_int2, integral_congr_ae h_ae0, integral_zero, add_zero]
  have h_split : (fun q ↦ φ q * (indA q.1 * indB q.2)) =
      fun q ↦ (E ∩ (A ×ˢ B)).indicator (fun _ ↦ (1 : ℝ)) q -
        c * (A ×ˢ B).indicator (fun _ ↦ (1 : ℝ)) q := by
    ext q; by_cases hq1 : q ∈ E <;> by_cases h1 : q.1 ∈ A <;> by_cases h2 : q.2 ∈ B <;>
      simp [φ, indA, indB, hq1, h1, h2]
  rw [h_split, integral_sub (integrable_ind (hE.inter (hA.prod hB)))
      ((integrable_ind (hA.prod hB)).const_mul c),
    integral_indicator_const (1 : ℝ) (hE.inter (hA.prod hB)), smul_eq_mul, mul_one,
    integral_const_mul, integral_indicator_const (1 : ℝ) (hA.prod hB), smul_eq_mul,
    mul_one] at h_rect
  change (P.restrict E) (A ×ˢ B) = ENNReal.ofReal c * P (A ×ˢ B)
  rw [Measure.restrict_apply (hA.prod hB), Set.inter_comm,
    ← ofReal_measureReal (measure_ne_top P _), ← ofReal_measureReal (measure_ne_top P (A ×ˢ B)),
    ← ENNReal.ofReal_mul measureReal_nonneg]
  exact congrArg ENNReal.ofReal (sub_eq_zero.mp h_rect)

/-- **Product ergodicity for `ℤ^d` lattice shifts**: if `d ≠ 0`, `ν` is an ergodic
`ℤ^d`-shift-invariant probability measure on `(Fin d → ℤ) → α`, and `μ = Measure.infinitePi
(fun _ ↦ ρ)` is the homogeneous i.i.d. product measure on `(Fin d → ℤ) → β` for a probability
measure `ρ`, then every measurable diagonally shift-invariant event `E` satisfies
`(ν.prod μ) E = 0 ∨ (ν.prod μ) E = 1`. -/
theorem prod_infinitePi_ergodic_zero_one {d : ℕ} [NeZero d] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {ν : Measure ((Fin d → ℤ) → α)}
    (hν : IsErgodicLatticeShift d ν) (ρ : Measure β) [IsProbabilityMeasure ρ]
    {E : Set (((Fin d → ℤ) → α) × ((Fin d → ℤ) → β))} (hE : MeasurableSet E)
    (hE_inv : ∀ h : Fin d → ℤ, prodLatticeShift h ⁻¹' E = E) :
    (ν.prod (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ)) E = 0 ∨
      (ν.prod (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ)) E = 1 := by
  classical
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  let μ := Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ; let P := ν.prod μ; let c : ℝ := P.real E
  let p : ((Fin d → ℤ) → α) → ℝ := fun f ↦ μ.real (Prod.mk f ⁻¹' E)
  have hp_m : Measurable p := (measurable_measure_prodMk_left hE).ennreal_toReal
  have hp_inv (h : Fin d → ℤ) (f : (Fin d → ℤ) → α) : p (latticeShift h f) = p f := by
    have h_pre : Prod.mk (latticeShift h f) ⁻¹' E = latticeShift (-h) ⁻¹' (Prod.mk f ⁻¹' E) := by
      ext g; have heq := congrArg (fun S ↦ (latticeShift h f, g) ∈ S) (hE_inv (-h))
      simp only [Set.mem_preimage, prodLatticeShift_apply, latticeShift_latticeShift,
        neg_add_cancel, latticeShift_zero] at heq; exact heq.symm.to_iff
    change (μ (Prod.mk (latticeShift h f) ⁻¹' E)).toReal = (μ (Prod.mk f ⁻¹' E)).toReal
    rw [h_pre]; dsimp only [μ]
    rw [(measurePreserving_latticeShift_infinitePi ρ (-h)).measure_preimage
      (measurable_prodMk_left hE).nullMeasurableSet]
  obtain ⟨c', hc'_ae⟩ := hν.ae_const_of_shiftInvariant hp_m hp_inv
  have hp_ae : ∀ᵐ f ∂ν, p f = c := by
    have h_int : ∫ f, p f ∂ν = c := by
      change ∫ f, (μ (Prod.mk f ⁻¹' E)).toReal ∂ν = P.real E
      rw [integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
        (Filter.Eventually.of_forall fun f ↦ measure_lt_top _ _), ← Measure.prod_apply hE]; rfl
    have hc_eq : c' = c := by
      rw [← h_int, integral_congr_ae hc'_ae, integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul]
    exact hc'_ae.mono fun _ hf ↦ hf.trans hc_eq
  let piSet : Set (Set (((Fin d → ℤ) → α) × ((Fin d → ℤ) → β))) :=
    Set.image2 (· ×ˢ ·) {A | MeasurableSet A} (measurableCylinders fun _ ↦ β)
  have hpi_gen : MeasurableSpace.generateFrom piSet =
      (inferInstance : MeasurableSpace (((Fin d → ℤ) → α) × ((Fin d → ℤ) → β))) :=
    generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet generateFrom_measurableCylinders
      isCountablySpanning_measurableSet
      ⟨fun _ ↦ Set.univ, fun _ ↦ univ_mem_measurableCylinders _, Set.iUnion_const _⟩
  have h_req : P.restrict E = ENNReal.ofReal c • P := by
    refine ext_of_generate_finite piSet hpi_gen.symm
      (MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_measurableCylinders) ?_ ?_
    · rintro _ ⟨A, hA, B, hB_cyl, rfl⟩
      obtain ⟨K, B₀, hB₀, rfl⟩ := (mem_measurableCylinders B).mp hB_cyl
      simpa only [smul_apply, smul_eq_mul, cylinder] using
        restrict_prod_rectangle_eq_smul hν.isLatticeShiftInvariant ρ hE hE_inv hp_ae hA hB₀
    · rw [Measure.restrict_apply_univ, smul_apply, smul_eq_mul, measure_univ, mul_one,
        ofReal_measureReal (measure_ne_top P _)]
  have hE_eq : P E = ENNReal.ofReal c * P E := by
    simpa only [Measure.restrict_apply hE, Set.inter_self, smul_apply, smul_eq_mul] using
      congrArg (fun M : Measure _ ↦ M E) h_req
  have hc_sq : c = c * c := by
    simpa [c, measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal measureReal_nonneg] using
      congrArg ENNReal.toReal hE_eq
  rcases mul_eq_zero.mp (show c * (c - 1) = 0 by linarith) with h0 | h1
  · left; change P E = 0; rw [← ofReal_measureReal (measure_ne_top P E)]; simp [c, h0]
  · right; change P E = 1; rw [← ofReal_measureReal (measure_ne_top P E)]
    exact (congrArg ENNReal.ofReal (sub_eq_zero.mp h1)).trans ENNReal.ofReal_one

/-- **Nontrivial witness** for `ProbabilityTheory.IsErgodicLatticeShift` and
`ProbabilityTheory.prod_infinitePi_ergodic_zero_one`: on `((Fin 1 → ℤ) → ℕ) × ((Fin 1 → ℤ) → Bool)`,
pairing `Measure.dirac (fun _ ↦ 0)` with fair coin flips gives an ergodic product system with a
shift-invariant event of probability `1` and a non-shift-invariant event of probability `1/2`. -/
theorem exists_nontrivial_latticeShift_ergodic_witness :
    ∃ (ν : Measure ((Fin 1 → ℤ) → ℕ)) (ρ : Measure Bool)
      (E_inv E_noninv : Set (((Fin 1 → ℤ) → ℕ) × ((Fin 1 → ℤ) → Bool))),
      IsErgodicLatticeShift 1 ν ∧ IsProbabilityMeasure ρ ∧
      MeasurableSet E_inv ∧ (∀ h : Fin 1 → ℤ, prodLatticeShift h ⁻¹' E_inv = E_inv) ∧
      (ν.prod (Measure.infinitePi fun _ : Fin 1 → ℤ ↦ ρ)) E_inv = 1 ∧
      MeasurableSet E_noninv ∧ ¬ (∀ h : Fin 1 → ℤ, prodLatticeShift h ⁻¹' E_noninv = E_noninv) ∧
      (ν.prod (Measure.infinitePi fun _ : Fin 1 → ℤ ↦ ρ)) E_noninv = 1 / 2 := by
  let ν : Measure ((Fin 1 → ℤ) → ℕ) := Measure.dirac (fun _ ↦ 0)
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let ρ : Measure Bool := bernoulliMeasure true false p
  let μ := Measure.infinitePi fun _ : Fin 1 → ℤ ↦ ρ
  let E_inv : Set (((Fin 1 → ℤ) → ℕ) × ((Fin 1 → ℤ) → Bool)) := {q | ∃ x : Fin 1 → ℤ, q.2 x = true}
  let E_noninv : Set (((Fin 1 → ℤ) → ℕ) × ((Fin 1 → ℤ) → Bool)) := {q | q.2 0 = true}
  have hν_erg := isErgodicLatticeShift_dirac_const 1 (0 : ℕ)
  have hE_m : MeasurableSet E_inv := by
    rw [show E_inv = ⋃ x : Fin 1 → ℤ, {q | q.2 x = true} by ext q; simp [E_inv]]
    exact MeasurableSet.iUnion fun x ↦
      (measurableSet_singleton true).preimage ((measurable_pi_apply x).comp measurable_snd)
  have hE_s (h : Fin 1 → ℤ) : prodLatticeShift h ⁻¹' E_inv = E_inv := by
    ext ⟨f, g⟩; simp only [Set.mem_preimage, prodLatticeShift_apply, E_inv, Set.mem_ofPred_eq,
      latticeShift_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x + h, hx⟩, fun ⟨y, hy⟩ ↦ ⟨y - h, by simpa [sub_add_cancel] using hy⟩⟩
  have hN_m : MeasurableSet E_noninv :=
    (measurableSet_singleton true).preimage
      ((measurable_pi_apply (0 : Fin 1 → ℤ)).comp measurable_snd)
  have hN_p : (ν.prod μ) E_noninv = 1 / 2 := by
    rw [show E_noninv = Set.univ ×ˢ ((fun g : (Fin 1 → ℤ) → Bool ↦ g 0) ⁻¹' {true}) by
        ext ⟨f, g⟩; simp [E_noninv],
      Measure.prod_prod, measure_univ, one_mul,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
      Measure.infinitePi_map_eval, ← ofReal_measureReal (measure_ne_top ρ _),
      show ρ.real {true} = 1 / 2 from
        bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
          (Set.mem_singleton true) Bool.false_ne_true,
      ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have hE_p : (ν.prod μ) E_inv = 1 :=
    (prod_infinitePi_ergodic_zero_one hν_erg ρ hE_m hE_s).resolve_left fun h0 ↦ by
      have hle : (ν.prod μ) E_noninv ≤ (ν.prod μ) E_inv := measure_mono fun q hq ↦ ⟨0, hq⟩
      rw [hN_p, h0] at hle; norm_num at hle
  have hN_ns : ¬ (∀ h : Fin 1 → ℤ, prodLatticeShift h ⁻¹' E_noninv = E_noninv) := by
    intro h_all; let h₁ : Fin 1 → ℤ := fun _ ↦ 1
    have heq := congrArg (fun S ↦ ((fun _ ↦ 0), fun x : Fin 1 → ℤ ↦ decide (x = 0)) ∈ S) (h_all h₁)
    simp only [Set.mem_preimage, prodLatticeShift_apply, E_noninv, Set.mem_ofPred_eq,
      latticeShift_apply, zero_add, decide_eq_true_eq] at heq
    exact absurd (congrFun (show h₁ = 0 by simpa using heq.symm) 0) (by simp [h₁])
  exact ⟨ν, ρ, E_inv, E_noninv, hν_erg, inferInstance, hE_m, hE_s, hE_p, hN_m, hN_ns, hN_p⟩

end ProductErgodicity

end ProbabilityTheory
