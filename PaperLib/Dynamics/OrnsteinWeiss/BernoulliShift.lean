module

public import PaperLib.Dynamics.OrnsteinWeiss.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import TauCeti.GroupTheory.Amenable.Foelner

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Cylinder.Approximation
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel
import TauCeti.MeasureTheory.Measure.UnitIntervalMap

/-!
# Generalized Bernoulli Shifts and Exact Amenable Entropy Formulas

Generalized Bernoulli shift spaces `MulAction.BernoulliShift G K` (`K^G`) with product σ-algebra,
infinite product measure `MulAction.BernoulliShift.measure G ν` (`ν^{⊗ G}`), and left shift action
`(g • ω) h = ω (g⁻¹ * h)`, together with base functoriality, product conjugacy, mixing, ergodicity,
atomlessness, essential freeness, coordinate-partition entropy, infinite entropy over atomless
standard Borel bases, exact Shannon entropy over finite alphabets for groups admitting Følner sets,
and finite-alphabet probability measures realizing prescribed Shannon entropies.

## Main declarations

- `MulAction.BernoulliShift`, `MulAction.BernoulliShift.ofFn`,
  `MulAction.BernoulliShift.measurableEquivPi`, `MulAction.BernoulliShift.measure`,
  `MulAction.BernoulliShift.measure_pi`: generalized Bernoulli shift `K^G` and law `ν^{⊗ G}`.
- `MulAction.BernoulliShift.mapBase`, `MulAction.BernoulliShift.isModZeroFactorMap_mapBase`,
  `MulAction.BernoulliShift.prodEquiv`, `MulAction.BernoulliShift.isModZeroConjugate_prod`:
  coordinatewise functoriality and product conjugacy.
- `MulAction.BernoulliShift.tendsto_measure_preimage_smul_inter`,
  `MulAction.BernoulliShift.nullSingletonClass_measure_of_exists_measure_lt_one`,
  `MulAction.BernoulliShift.measure_fixedBy_eq_zero_of_exists_measure_lt_one`,
  `MulAction.BernoulliShift.isEssentiallyFree_of_exists_measure_lt_one`: mixing, ergodicity,
  atomlessness, and essential freeness over infinite groups.
- `MulAction.BernoulliShift.coordPartition`,
  `MulAction.BernoulliShift.amenablePartitionEntropy_coordPartition`,
  `MulAction.BernoulliShift.amenableKSEntropy_eq_top_of_nullSingletonClass`,
  `MulAction.BernoulliShift.amenableKSEntropy_eq_of_hasFoelnerSets`,
  `MulAction.BernoulliShift.amenableKSEntropy_uniformOn_eq_log_card`: amenable entropy formulas.
- `MeasureTheory.exists_probabilityMeasure_fin_shannonEntropy_eq`,
  `MeasureTheory.exists_probabilityMeasure_bool_two_mul_shannonEntropy_le`: prescribed entropies.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise symmDiff Topology

private lemma sum_erase_empty_image {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩, fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, sum_image hinj, ← sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (mem_filter.mp ha).2, hg], add_zero]

private lemma sum_negMulLog_prod_fin {α : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∑ a : α, w a = 1) (n : ℕ) :
    ∑ u : Fin n → α, Real.negMulLog (∏ i : Fin n, w (u i)) =
      (n : ℝ) * ∑ a : α, Real.negMulLog (w a) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ α), Fintype.sum_prod_type]
    have hstep (a : α) (u : Fin n → α) :
        Real.negMulLog (∏ i : Fin (n + 1), w (Fin.consEquiv (fun _ ↦ α) (a, u) i)) =
          (∏ i : Fin n, w (u i)) * Real.negMulLog (w a) +
            w a * Real.negMulLog (∏ i : Fin n, w (u i)) :=
      (congrArg Real.negMulLog <| by
        rw [← Fin.prod_cons]; exact prod_congr rfl fun i _ ↦ Fin.cases rfl (fun _ ↦ rfl) i).trans
        (Real.negMulLog_mul _ _)
    have hp1 : ∑ u : Fin n → α, ∏ i : Fin n, w (u i) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) ↦ w a)]; simp [hw]
    simp_rw [hstep, sum_add_distrib, ← sum_mul, hp1, one_mul, ← mul_sum, ← sum_mul, hw, one_mul,
      ih, Nat.cast_add, Nat.cast_one]; ring

private lemma sum_negMulLog_prod {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {w : α → ℝ}
    (hw : ∑ a : α, w a = 1) :
    ∑ u : ι → α, Real.negMulLog (∏ i : ι, w (u i)) =
      (Fintype.card ι : ℝ) * ∑ a : α, Real.negMulLog (w a) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  rw [Fintype.sum_equiv (Equiv.arrowCongr e (.refl α)) _
    (fun u : Fin (Fintype.card ι) → α ↦ Real.negMulLog (∏ j : Fin (Fintype.card ι), w (u j)))
    fun u ↦ congrArg Real.negMulLog <| Fintype.prod_equiv e (fun i ↦ w (u i))
      (fun j ↦ w (Equiv.arrowCongr e (.refl α) u j)) fun i ↦ by simp [Equiv.arrowCongr_apply]]
  exact sum_negMulLog_prod_fin hw (Fintype.card ι)

private lemma partitionEntropy_ofFibers {X κ : Type*} [MeasurableSpace X] [Fintype κ]
    (μ : Measure X) (g : X → κ) :
    partitionEntropy μ (Finpartition.ofFibers g) =
      ∑ w : κ, Real.negMulLog (μ.real (g ⁻¹' {w})) := by
  classical
  rw [partitionEntropy_def, show (Finpartition.ofFibers g).parts =
      (Finset.univ.image fun w : κ ↦ g ⁻¹' {w}).erase ∅ by
    ext B; simp only [Finpartition.mem_ofFibers_parts, mem_erase, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, h⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, h ▸ rfl⟩, g x, h⟩, ?_⟩
    rintro ⟨hB, w, rfl⟩; obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hB
    exact ⟨x, by simpa using hx ▸ rfl⟩]
  exact sum_erase_empty_image Finset.univ (fun w : κ ↦ g ⁻¹' {w})
    (fun _ _ _ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage g) _ (by simp [Measure.real])

private lemma shannonEntropy_uniformOn_univ {K : Type*} [Fintype K] [Nonempty K]
    [MeasurableSpace K] [DiscreteMeasurableSpace K] :
    (∑ a : K, Real.negMulLog ((uniformOn (Set.univ : Set K)).real {a})) =
      Real.log (Fintype.card K) := by
  have hpt (a : K) : (uniformOn (Set.univ : Set K)).real {a} = (Fintype.card K : ℝ)⁻¹ := by
    rw [Measure.real, uniformOn_univ, Measure.count_singleton a, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
  simp_rw [hpt, Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg, sum_const, card_univ,
    nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card K : ℝ) ≠ 0), one_mul]

private lemma abs_measureReal_sub_le_symmDiff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |μ.real A - μ.real B| ≤ μ.real (A ∆ B) :=
  abs_sub_le_iff.mpr
    ⟨(by linarith [measureReal_inter_add_sdiff (μ := μ) hB (s := A),
        measureReal_mono (μ := μ) (Set.inter_subset_right (s := A) (t := B))] :
        μ.real A - μ.real B ≤ μ.real (A \ B)).trans (measureReal_mono fun _ ↦ Or.inl),
     (by linarith [measureReal_inter_add_sdiff (μ := μ) hA (s := B),
        measureReal_mono (μ := μ) (Set.inter_subset_right (s := B) (t := A))] :
        μ.real B - μ.real A ≤ μ.real (B \ A)).trans (measureReal_mono fun _ ↦ Or.inr)⟩

namespace MulAction

/-- **Generalized Bernoulli shift space** `Ω_G(K) = K^G` of configurations `G → K`. Defined as a
separate type rather than an `abbrev` so that the left shift `MulAction G (BernoulliShift G K)`
never collides with pointwise `Pi.instSMul` when `G` also acts on `K`. -/
def BernoulliShift (G K : Type*) : Type _ := G → K

namespace BernoulliShift

/-- Equivalence packaging a function `G → K` as an element of `BernoulliShift G K`. -/
def ofFn {G K : Type*} : (G → K) ≃ BernoulliShift G K := Equiv.refl (G → K)

/-- Coercion of a configuration `ω : BernoulliShift G K` to its underlying function `G → K`. -/
instance {G K : Type*} : CoeFun (BernoulliShift G K) (fun _ ↦ G → K) := ⟨ofFn.symm⟩

/-- Configurations in `BernoulliShift G K` are determined by their coordinate values. -/
@[ext] theorem ext {G K : Type*} {ω₁ ω₂ : BernoulliShift G K} (h : ∀ g : G, ω₁ g = ω₂ g) :
    ω₁ = ω₂ := funext h

@[simp, grind =] lemma ofFn_apply {G K : Type*} (f : G → K) (g : G) : ofFn f g = f g := rfl

@[simp, grind =] lemma ofFn_symm_apply {G K : Type*} (ω : BernoulliShift G K) (g : G) :
    ofFn.symm ω g = ω g := rfl

@[simp] lemma ofFn_coe {G K : Type*} (ω : BernoulliShift G K) : ofFn (ω : G → K) = ω := rfl

/-- `BernoulliShift G K` is nonempty whenever the alphabet `K` is nonempty. -/
instance {G K : Type*} [Nonempty K] : Nonempty (BernoulliShift G K) :=
  inferInstanceAs (Nonempty (G → K))

/-- Product measurable space `𝓑_K^{⊗ G}` on `BernoulliShift G K`. -/
instance {G K : Type*} [MeasurableSpace K] : MeasurableSpace (BernoulliShift G K) :=
  inferInstanceAs (MeasurableSpace (G → K))

/-- For countable `G` and standard Borel `K`, `BernoulliShift G K` is a standard Borel space. -/
instance {G K : Type*} [Countable G] [MeasurableSpace K] [StandardBorelSpace K] :
    StandardBorelSpace (BernoulliShift G K) := inferInstanceAs (StandardBorelSpace (G → K))

/-- Measurable equivalence identifying `BernoulliShift G K` with the product space `G → K`. -/
def measurableEquivPi (G K : Type*) [MeasurableSpace K] : BernoulliShift G K ≃ᵐ (G → K) :=
  MeasurableEquiv.refl (G → K)

@[simp, grind =] lemma measurableEquivPi_apply {G K : Type*} [MeasurableSpace K]
    (ω : BernoulliShift G K) (g : G) : measurableEquivPi G K ω g = ω g := rfl

@[simp, grind =] lemma measurableEquivPi_symm_apply {G K : Type*} [MeasurableSpace K]
    (f : G → K) (g : G) : (measurableEquivPi G K).symm f g = f g := rfl

/-- Evaluation at coordinate `g : G` is measurable on `BernoulliShift G K`. -/
@[fun_prop] theorem measurable_eval {G K : Type*} [MeasurableSpace K] (g : G) :
    Measurable (fun ω : BernoulliShift G K ↦ ω g) := measurable_pi_apply g

/-- A map into `BernoulliShift G K` built via `ofFn` is measurable when all coordinates are. -/
theorem measurable_ofFn_comp {α G K : Type*} [MeasurableSpace α] [MeasurableSpace K]
    {f : α → G → K} (hf : ∀ g : G, Measurable fun a ↦ f a g) :
    Measurable (fun a ↦ ofFn (f a)) := measurable_pi_iff.mpr hf

/-- Infinite product probability measure `ν^{⊗ G}` on `BernoulliShift G K`. -/
noncomputable def measure (G : Type*) {K : Type*} [MeasurableSpace K] (ν : Measure K) :
    Measure (BernoulliShift G K) := show Measure (G → K) from Measure.infinitePi fun _ : G ↦ ν

lemma measure_def (G : Type*) {K : Type*} [MeasurableSpace K] (ν : Measure K) :
    measure G ν = (show Measure (G → K) from Measure.infinitePi fun _ : G ↦ ν) := rfl

/-- The infinite product `measure G ν` of a probability measure `ν` is a probability measure. -/
instance {G K : Type*} [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (measure G ν) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ : G ↦ ν))

/-- `measurableEquivPi G K` transports `measure G ν` to `Measure.infinitePi (fun _ : G ↦ ν)`. -/
theorem measurePreserving_measurableEquivPi (G : Type*) {K : Type*} [MeasurableSpace K]
    (ν : Measure K) :
    MeasurePreserving (measurableEquivPi G K) (measure G ν) (Measure.infinitePi fun _ : G ↦ ν) :=
  MeasurePreserving.id _

/-- Cylinder measure formula `ν^{⊗ G}({ω | ∀ g ∈ s, ω g ∈ t g}) = ∏ g ∈ s, ν (t g)`. -/
theorem measure_pi {G K : Type*} [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    {s : Finset G} {t : G → Set K} (ht : ∀ g ∈ s, MeasurableSet (t g)) :
    measure G ν {ω : BernoulliShift G K | ∀ g ∈ s, ω g ∈ t g} = ∏ g ∈ s, ν (t g) :=
  Measure.infinitePi_pi (fun _ : G ↦ ν) ht

/-- Left shift action `G ↷ BernoulliShift G K` defined by `(g • ω) h = ω (g⁻¹ * h)`. -/
instance {G K : Type*} [Group G] : MulAction G (BernoulliShift G K) where
  smul g ω := ofFn fun h ↦ ω (g⁻¹ * h)
  one_smul ω := by ext h; change ω (1⁻¹ * h) = ω h; simp
  mul_smul g₁ g₂ ω := by ext h; change ω ((g₁ * g₂)⁻¹ * h) = ω (g₂⁻¹ * (g₁⁻¹ * h)); simp [mul_assoc]

@[simp, grind =] lemma smul_apply {G K : Type*} [Group G] (g : G) (ω : BernoulliShift G K) (h : G) :
    (g • ω) h = ω (g⁻¹ * h) := rfl

/-- Left shift by each `g : G` is measurable with respect to the product σ-algebra. -/
instance {G K : Type*} [Group G] [MeasurableSpace K] :
    MeasurableConstSMul G (BernoulliShift G K) where
  measurable_const_smul g := measurable_ofFn_comp fun h ↦ measurable_eval (g⁻¹ * h)

/-- The infinite product measure `measure G ν` is invariant under the left `G`-shift action. -/
instance {G K : Type*} [Group G] [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν] :
    SMulInvariantMeasure G (BernoulliShift G K) (measure G ν) where
  measure_preimage_smul g _ hs :=
    (⟨measurable_const_smul g, Measure.map_infinitePi_infinitePi_of_inj
      (f := fun h : G ↦ g⁻¹ * h) (mul_right_injective _)⟩ :
      MeasurePreserving (g • ·) (measure G ν) (measure G ν)).measure_preimage hs.nullMeasurableSet

/-- Coordinatewise pushforward `Ω_G(K) → Ω_G(L)` induced by a base map `f : K → L`. -/
def mapBase (G : Type*) {K L : Type*} (f : K → L) (ω : BernoulliShift G K) :
    BernoulliShift G L := ofFn fun h ↦ f (ω h)

lemma mapBase_def (G : Type*) {K L : Type*} (f : K → L) (ω : BernoulliShift G K) :
    mapBase G f ω = ofFn fun h ↦ f (ω h) := rfl

@[simp, grind =] lemma mapBase_apply {G K L : Type*} (f : K → L) (ω : BernoulliShift G K) (h : G) :
    mapBase G f ω h = f (ω h) := rfl

@[simp] lemma mapBase_id {G K : Type*} (ω : BernoulliShift G K) : mapBase G id ω = ω := rfl

@[simp] lemma mapBase_comp {G K L M : Type*} (g : L → M) (f : K → L) (ω : BernoulliShift G K) :
    mapBase G (g ∘ f) ω = mapBase G g (mapBase G f ω) := rfl

/-- `mapBase G f` commutes strictly with the left `G`-shift action. -/
@[simp, grind =] theorem mapBase_smul {G K L : Type*} [Group G] (f : K → L) (g : G)
    (ω : BernoulliShift G K) : mapBase G f (g • ω) = g • mapBase G f ω := rfl

/-- `mapBase G f` is measurable whenever `f : K → L` is measurable. -/
theorem measurable_mapBase {G K L : Type*} [MeasurableSpace K] [MeasurableSpace L]
    {f : K → L} (hf : Measurable f) : Measurable (mapBase G f) :=
  measurable_ofFn_comp fun h ↦ hf.comp (measurable_eval h)

/-- `mapBase G f` pushes `measure G ν` forward to `measure G η` whenever `f` preserves `(ν, η)`. -/
theorem measurePreserving_mapBase (G : Type*) {K L : Type*} [MeasurableSpace K] [MeasurableSpace L]
    {ν : Measure K} {η : Measure L} [IsProbabilityMeasure ν] {f : K → L}
    (hf : MeasurePreserving f ν η) : MeasurePreserving (mapBase G f) (measure G ν) (measure G η) :=
  ⟨measurable_mapBase hf.measurable, by
    change (Measure.infinitePi fun _ : G ↦ ν).map (fun (ω : G → K) (h : G) ↦ f (ω h)) =
      Measure.infinitePi fun _ : G ↦ η
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ hf.measurable)]; simp [hf.map_eq]⟩

/-- Any measure-preserving base map `f : (K, ν) → (L, η)` induces a mod-zero measurable factor map
`mapBase G f` between the generalized Bernoulli shifts. -/
theorem isModZeroFactorMap_mapBase (G : Type*) {K L : Type*} [Group G] [MeasurableSpace K]
    [MeasurableSpace L] {ν : Measure K} {η : Measure L} [IsProbabilityMeasure ν] {f : K → L}
    (hf : MeasurePreserving f ν η) :
    IsModZeroFactorMap G (measure G ν) (measure G η) (mapBase G f) :=
  ⟨measurePreserving_mapBase G hf, fun g ↦ Eventually.of_forall (mapBase_smul f g)⟩

/-- Coordinatewise measurable equivalence `Ω_G(K × L) ≃ᵐ Ω_G(K) × Ω_G(L)`. -/
def prodEquiv (G K L : Type*) [MeasurableSpace K] [MeasurableSpace L] :
    BernoulliShift G (K × L) ≃ᵐ BernoulliShift G K × BernoulliShift G L where
  toFun ω := (mapBase G Prod.fst ω, mapBase G Prod.snd ω)
  invFun p := ofFn fun h ↦ (p.1 h, p.2 h)
  left_inv ω := by ext h <;> rfl
  right_inv p := Prod.ext (by ext h; rfl) (by ext h; rfl)
  measurable_toFun := (measurable_mapBase measurable_fst).prodMk (measurable_mapBase measurable_snd)
  measurable_invFun := measurable_ofFn_comp fun h ↦
    ((measurable_eval h).comp measurable_fst).prodMk ((measurable_eval h).comp measurable_snd)

lemma prodEquiv_apply {G K L : Type*} [MeasurableSpace K] [MeasurableSpace L]
    (ω : BernoulliShift G (K × L)) :
    prodEquiv G K L ω = (mapBase G Prod.fst ω, mapBase G Prod.snd ω) := rfl

@[simp, grind =] lemma prodEquiv_fst {G K L : Type*} [MeasurableSpace K] [MeasurableSpace L]
    (ω : BernoulliShift G (K × L)) : (prodEquiv G K L ω).1 = mapBase G Prod.fst ω := rfl

@[simp, grind =] lemma prodEquiv_snd {G K L : Type*} [MeasurableSpace K] [MeasurableSpace L]
    (ω : BernoulliShift G (K × L)) : (prodEquiv G K L ω).2 = mapBase G Prod.snd ω := rfl

@[simp, grind =] lemma prodEquiv_symm_apply {G K L : Type*} [MeasurableSpace K] [MeasurableSpace L]
    (p : BernoulliShift G K × BernoulliShift G L) (h : G) :
    (prodEquiv G K L).symm p h = (p.1 h, p.2 h) := rfl

/-- `prodEquiv G K L` is strictly `G`-equivariant for the diagonal left shift action. -/
@[simp, grind =] theorem prodEquiv_smul {G K L : Type*} [Group G] [MeasurableSpace K]
    [MeasurableSpace L] (g : G) (ω : BernoulliShift G (K × L)) :
    prodEquiv G K L (g • ω) = g • prodEquiv G K L ω := rfl

/-- `prodEquiv G K L` transports `measure G (ν.prod η)` onto `(measure G ν).prod (measure G η)`. -/
theorem measurePreserving_prodEquiv (G : Type*) {K L : Type*} [MeasurableSpace K]
    [MeasurableSpace L] (ν : Measure K) (η : Measure L)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η] :
    MeasurePreserving (prodEquiv G K L)
      (measure G (ν.prod η)) ((measure G ν).prod (measure G η)) := by
  have hsymm : MeasurePreserving (prodEquiv G K L).symm
      ((measure G ν).prod (measure G η)) (measure G (ν.prod η)) :=
    ⟨(prodEquiv G K L).symm.measurable, by
    change Measure.map (MeasurableEquiv.arrowProdEquivProdArrow K L G).symm
      ((Measure.infinitePi fun _ : G ↦ ν).prod (Measure.infinitePi fun _ : G ↦ η)) =
      Measure.infinitePi fun _ : G ↦ ν.prod η
    refine ((Measure.isProjectiveLimit_infinitePi (fun _ : G ↦ ν.prod η)).unique fun s ↦ ?_).symm
    rw [Measure.map_map (Finset.measurable_restrict s)
      (MeasurableEquiv.arrowProdEquivProdArrow K L G).symm.measurable]
    have hcomp : (s.restrict : (G → K × L) → (s → K × L)) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow K L G).symm =
        (MeasurableEquiv.arrowProdEquivProdArrow K L s).symm ∘
          Prod.map (s.restrict : (G → K) → (s → K)) (s.restrict : (G → L) → (s → L)) := rfl
    rw [hcomp, ← Measure.map_map (MeasurableEquiv.arrowProdEquivProdArrow K L s).symm.measurable
      ((Finset.measurable_restrict s).prodMap (Finset.measurable_restrict s)),
      ← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s),
      Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
    exact (measurePreserving_arrowProdEquivProdArrow K L s
      (fun _ : s ↦ ν) (fun _ : s ↦ η)).symm.map_eq⟩
  exact hsymm.symm (prodEquiv G K L).symm

/-- The generalized Bernoulli shift over `(K × L, ν.prod η)` is mod-zero measurably conjugate to
the product action on `(Ω_G(K) × Ω_G(L), ν^{⊗ G} × η^{⊗ G})`. -/
theorem isModZeroConjugate_prod (G : Type*) {K L : Type*} [Group G] [MeasurableSpace K]
    [MeasurableSpace L] (ν : Measure K) (η : Measure L)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure η] :
    IsModZeroConjugate G (measure G (ν.prod η)) ((measure G ν).prod (measure G η)) :=
  IsModZeroConjugate.of_measurableEquiv (prodEquiv G K L)
    (measurePreserving_prodEquiv G ν η) prodEquiv_smul

/-- **Mixing of generalized Bernoulli shifts**: for any group `G`, probability space
`(K, ν)`, and measurable sets `A, B ⊆ BernoulliShift G K`,
`ν^{⊗ G}((g • ·)⁻¹ A ∩ B) → ν^{⊗ G}(A) * ν^{⊗ G}(B)` along `Filter.cofinite`. -/
theorem tendsto_measure_preimage_smul_inter {G K : Type*} [Group G]
    [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    {A B : Set (BernoulliShift G K)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun g : G ↦ measure G ν ((g • ·) ⁻¹' A ∩ B))
      cofinite (𝓝 (measure G ν A * measure G ν B)) := by
  classical
  let μ : Measure (BernoulliShift G K) := measure G ν
  have hreal : Tendsto (fun g : G ↦ μ.real ((g • ·) ⁻¹' A ∩ B))
      cofinite (𝓝 (μ.real A * μ.real B)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨F₁, S₁, hS₁, hA_lt⟩ := TauCeti.MeasureTheory.exists_cylinder_measure_symmDiff_lt
      (ρ := Measure.infinitePi fun _ : G ↦ ν) hA.nullMeasurableSet
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4))
    obtain ⟨F₂, S₂, hS₂, hB_lt⟩ := TauCeti.MeasureTheory.exists_cylinder_measure_symmDiff_lt
      (ρ := Measure.infinitePi fun _ : G ↦ ν) hB.nullMeasurableSet
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / 4))
    let C₁ : Set (BernoulliShift G K) := cylinder F₁ S₁
    let C₂ : Set (BernoulliShift G K) := cylinder F₂ S₂
    have hC₁ : MeasurableSet C₁ := hS₁.cylinder; have hC₂ : MeasurableSet C₂ := hS₂.cylinder
    have hsd₁ : μ.real (A ∆ C₁) < ε / 4 := symmDiff_comm C₁ A ▸ ENNReal.toReal_lt_of_lt_ofReal hA_lt
    have hsd₂ : μ.real (B ∆ C₂) < ε / 4 := symmDiff_comm C₂ B ▸ ENNReal.toReal_lt_of_lt_ofReal hB_lt
    have hindep := ProbabilityTheory.iIndepFun_infinitePi
      (P := fun _ : G ↦ ν) (X := fun _ (x : K) ↦ x) (fun _ ↦ measurable_id)
    have hev : ∀ᶠ g in cofinite, g ∉ F₁ * F₂⁻¹ :=
      eventually_cofinite.mpr ((F₁ * F₂⁻¹).finite_toSet.subset fun _ hg ↦ by simpa using hg)
    filter_upwards [hev] with g hg
    let F₁' : Finset G := g⁻¹ • F₁
    have hdisj : Disjoint F₁' F₂ := Finset.disjoint_left.mpr fun _ hk₁ hk₂ ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_smul_finset.mp hk₁
      exact hg (Finset.mem_mul.mpr ⟨a, ha, (g⁻¹ • a)⁻¹, Finset.inv_mem_inv hk₂,
        by simp [smul_eq_mul]⟩)
    let φ : (F₁' → K) → (F₁ → K) := fun u i ↦
      u ⟨g⁻¹ * i.val, Finset.mem_smul_finset.mpr ⟨i.val, i.property, rfl⟩⟩
    have hmul_eq : μ.real ((g • ·) ⁻¹' C₁ ∩ C₂) = μ.real C₁ * μ.real C₂ := by
      have hind := hindep.indepFun_finset F₁' F₂ hdisj (fun i ↦ measurable_pi_apply i)
      have hmeas_eq : μ ((g • ·) ⁻¹' C₁ ∩ C₂) = μ ((g • ·) ⁻¹' C₁) * μ C₂ :=
        hind.measure_inter_preimage_eq_mul (φ ⁻¹' S₁) S₂
          ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _) hS₁) hS₂
      rw [Measure.real, hmeas_eq, measure_preimage_smul μ g C₁, ENNReal.toReal_mul]; rfl
    have hsub : (((g • ·) ⁻¹' A ∩ B) ∆ ((g • ·) ⁻¹' C₁ ∩ C₂)) ⊆
        (g • ·) ⁻¹' (A ∆ C₁) ∪ (B ∆ C₂) := by
      intro ω; simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage]
      tauto
    have hdiff₁ : |μ.real ((g • ·) ⁻¹' A ∩ B) - μ.real C₁ * μ.real C₂| ≤
        μ.real (A ∆ C₁) + μ.real (B ∆ C₂) := by
      rw [← hmul_eq]
      exact (abs_measureReal_sub_le_symmDiff ((hA.preimage (measurable_const_smul g)).inter hB)
        ((hC₁.preimage (measurable_const_smul g)).inter hC₂)).trans
        ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
          (by dsimp only [Measure.real]; rw [measure_preimage_smul μ g (A ∆ C₁)])))
    have hdiff₂ : |μ.real C₁ * μ.real C₂ - μ.real A * μ.real B| ≤
        μ.real (A ∆ C₁) + μ.real (B ∆ C₂) := by
      have hB1 : μ.real B ≤ 1 := (measureReal_mono (Set.subset_univ B)).trans_eq (by simp)
      have hC₁1 : μ.real C₁ ≤ 1 := (measureReal_mono (Set.subset_univ C₁)).trans_eq (by simp)
      have hdA := symmDiff_comm C₁ A ▸ abs_measureReal_sub_le_symmDiff (μ := μ) hC₁ hA
      have hdB := symmDiff_comm C₂ B ▸ abs_measureReal_sub_le_symmDiff (μ := μ) hC₂ hB
      rw [show μ.real C₁ * μ.real C₂ - μ.real A * μ.real B =
          μ.real C₁ * (μ.real C₂ - μ.real B) + (μ.real C₁ - μ.real A) * μ.real B by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
      nlinarith [measureReal_nonneg (μ := μ) (s := B), measureReal_nonneg (μ := μ) (s := C₁),
        abs_nonneg (μ.real C₁ - μ.real A), abs_nonneg (μ.real C₂ - μ.real B)]
    rw [Real.dist_eq]
    linarith [abs_sub_le (μ.real ((g • ·) ⁻¹' A ∩ B)) (μ.real C₁ * μ.real C₂) (μ.real A * μ.real B)]
  have hconv := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_mul measureReal_nonneg] at hconv; dsimp only [Measure.real] at hconv
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    at hconv
  exact hconv.congr fun _ ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- **Ergodicity of generalized Bernoulli shifts**: for any infinite group `G` and probability space
`(K, ν)`, the left shift `G ↷ (BernoulliShift G K, measure G ν)` is ergodic. -/
instance {G K : Type*} [Group G] [Infinite G] [MeasurableSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν] :
    ErgodicSMul G (BernoulliShift G K) (measure G ν) where
  toSMulInvariantMeasure := inferInstance
  aeconst_of_forall_preimage_smul_ae_eq {s} hs hinv := by
    have hconst (g : G) : measure G ν ((g • ·) ⁻¹' s ∩ s) = measure G ν s :=
      measure_congr (((hinv g).inter .rfl).trans (by rw [Set.inter_self]))
    have hlim := tendsto_measure_preimage_smul_inter ν hs hs; simp_rw [hconst] at hlim
    have heq : measure G ν s = measure G ν s * measure G ν s :=
      tendsto_nhds_unique tendsto_const_nhds hlim
    have hreal : (measure G ν).real s * (1 - (measure G ν).real s) = 0 := by
      linarith [show (measure G ν).real s = (measure G ν).real s * (measure G ν).real s by
        simpa [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal heq]
    rw [eventuallyEmptyOrUniv_iff']
    rcases mul_eq_zero.mp hreal with h0 | h1
    · exact Or.inl (ae_eq_empty.mpr ((measureReal_eq_zero_iff (μ := measure G ν)).mp h0))
    · have hs1 : measure G ν s = 1 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (measure G ν) s),
          show (measure G ν s).toReal = 1 from show (measure G ν).real s = 1 by linarith,
          ENNReal.ofReal_one]
      exact Or.inr (ae_eq_univ.mpr ((prob_compl_eq_zero_iff hs).mpr hs1))

private lemma max_measure_compl_lt_one {K : Type*} [MeasurableSpace K] (ν : Measure K)
    [IsProbabilityMeasure ν] {E : Set K} (hE : MeasurableSet E)
    (hE0 : 0 < ν E) (hE1 : ν E < 1) : max (ν E) (ν Eᶜ) < 1 :=
  max_lt hE1 (lt_of_le_of_ne prob_le_one fun hEc1 ↦ by
    have hsum := measure_add_measure_compl hE (μ := ν); rw [hEc1, measure_univ] at hsum
    exact hE0.ne' ((ENNReal.add_left_inj ENNReal.one_ne_top).mp (by simpa using hsum)))

/-- **Atomlessness of generalized Bernoulli shifts**: if `G` is infinite and `(K, ν)` admits a
measurable subset `E` with `0 < ν E < 1`, then `measure G ν` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_measure_of_exists_measure_lt_one {G K : Type*} [Infinite G]
    [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    {E : Set K} (hE : MeasurableSet E) (hE0 : 0 < ν E) (hE1 : ν E < 1) :
    NullSingletonClass (measure G ν) where
  measure_singleton ω₀ := by
    classical
    refine le_antisymm (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (max_measure_compl_lt_one ν hE hE0 hE1))
      fun N ↦ ?_) zero_le
    obtain ⟨I, hI⟩ := Infinite.exists_subset_card_eq G N
    let t : G → Set K := fun g ↦ if ω₀ g ∈ E then E else Eᶜ
    have ht : ∀ g ∈ I, MeasurableSet (t g) := fun g _ ↦ by
      dsimp only [t]; split_ifs <;> [exact hE; exact hE.compl]
    calc measure G ν {ω₀}
        ≤ measure G ν {ω | ∀ g ∈ I, ω g ∈ t g} := measure_mono fun _ h g _ ↦ by
          rw [Set.mem_singleton_iff.mp h]; dsimp only [t]; split_ifs with h' <;> exact h'
      _ = ∏ g ∈ I, ν (t g) := measure_pi ν ht
      _ ≤ ∏ _g ∈ I, max (ν E) (ν Eᶜ) := by
          gcongr with g _; dsimp only [t]
          split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = (max (ν E) (ν Eᶜ)) ^ N := by rw [Finset.prod_const, hI]

private lemma exists_finset_card_eq_and_disjoint_inv_smul {G : Type*} [Group G] [Infinite G]
    [DecidableEq G] {g : G} (hg : g ≠ 1) (N : ℕ) :
    ∃ I : Finset G, I.card = N ∧ Disjoint I (g⁻¹ • I) := by
  induction N with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨I, hcard, hdisj⟩ := ih
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (I ∪ (g • I) ∪ (g⁻¹ • I))
    have haI : a ∉ I := fun h ↦ ha (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hagI : a ∉ g • I := fun h ↦ ha (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hagiI : a ∉ g⁻¹ • I := fun h ↦ ha (Finset.mem_union_right _ h)
    refine ⟨insert a I, by rw [Finset.card_insert_of_notMem haI, hcard], ?_⟩
    rw [Finset.smul_finset_insert, Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    refine ⟨fun hmem ↦ ?_, fun hmem ↦ hagI
      (Finset.mem_smul_finset.mpr ⟨g⁻¹ • a, hmem, by simp [smul_eq_mul]⟩), hdisj⟩
    rcases Finset.mem_insert.mp hmem with heq | hmem'
    · exact hg (inv_eq_one.mp (mul_right_cancel (b := a) (by simpa [smul_eq_mul] using heq.symm)))
    · exact hagiI hmem'

/-- For an infinite group `G` and any non-identity `g ≠ 1`, the fixed-point set
`fixedBy (BernoulliShift G K) g` has `measure G ν`-measure zero whenever `(K, ν)` admits a
measurable set `E` with `0 < ν E < 1`. -/
theorem measure_fixedBy_eq_zero_of_exists_measure_lt_one {G K : Type*} [Group G] [Infinite G]
    [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    {E : Set K} (hE : MeasurableSet E) (hE0 : 0 < ν E) (hE1 : ν E < 1)
    {g : G} (hg : g ≠ 1) :
    measure G ν (fixedBy (BernoulliShift G K) g) = 0 := by
  classical
  let μ := measure G ν
  refine le_antisymm (ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (max_measure_compl_lt_one ν hE hE0 hE1))
    fun N ↦ ?_) zero_le
  obtain ⟨I, hIcard, hdisj⟩ := exists_finset_card_eq_and_disjoint_inv_smul hg N
  let tB (y : I → Bool) (k : G) : Set K :=
    if hk : k ∈ I then (if y ⟨k, hk⟩ then E else Eᶜ) else Set.univ
  let tD (y : I → Bool) (k : G) : Set K :=
    if hk : k ∈ I then (if y ⟨k, hk⟩ then E else Eᶜ)
    else if hk' : g * k ∈ I then (if y ⟨g * k, hk'⟩ then E else Eᶜ) else Set.univ
  let baseCyl (y : I → Bool) : Set (BernoulliShift G K) := {ω | ∀ k ∈ I, ω k ∈ tB y k}
  let diagCyl (y : I → Bool) : Set (BernoulliShift G K) := {ω | ∀ k ∈ I ∪ g⁻¹ • I, ω k ∈ tD y k}
  have hsub : fixedBy (BernoulliShift G K) g ⊆ ⋃ y : I → Bool, diagCyl y := fun ω hω ↦ by
    rw [Set.mem_iUnion]; refine ⟨fun i ↦ decide (ω i.val ∈ E), fun k _ ↦ ?_⟩
    have hxk : ω k = ω (g * k) := by
      simpa [smul_apply] using congrArg (· (g * k)) (mem_fixedBy.mp hω)
    dsimp only [tD]; split_ifs with hkI hy₁ hgkI hy₂
    · exact of_decide_eq_true hy₁
    · exact of_decide_eq_false (Bool.eq_false_of_ne_true hy₁)
    · exact hxk ▸ of_decide_eq_true hy₂
    · exact hxk ▸ of_decide_eq_false (Bool.eq_false_of_ne_true hy₂)
    · exact Set.mem_univ _
  have hdiag_le (y : I → Bool) : μ (diagCyl y) ≤ μ (baseCyl y) * (max (ν E) (ν Eᶜ)) ^ N := by
    have hmD (k : G) : MeasurableSet (tD y k) := by
      dsimp only [tD]; split_ifs <;> first | exact hE | exact hE.compl | exact .univ
    have hmB (k : G) : MeasurableSet (tB y k) := by
      dsimp only [tB]; split_ifs <;> first | exact hE | exact hE.compl | exact .univ
    rw [show μ (diagCyl y) = _ from measure_pi ν fun k _ ↦ hmD k,
      show μ (baseCyl y) = _ from measure_pi ν fun k _ ↦ hmB k, Finset.prod_union hdisj,
      Finset.prod_congr (g := fun k ↦ ν (tB y k)) rfl fun k hk ↦ by dsimp only [tD, tB]; simp [hk]]
    gcongr
    calc (∏ k ∈ g⁻¹ • I, ν (tD y k)) ≤ ∏ _k ∈ g⁻¹ • I, max (ν E) (ν Eᶜ) := by
          gcongr with k hk; have hkI : k ∉ I := Finset.disjoint_right.mp hdisj hk
          have hgkI : g * k ∈ I := by
            obtain ⟨m, hm, rfl⟩ := Finset.mem_smul_finset.mp hk; simpa [smul_eq_mul] using hm
          simp only [tD, hkI, dite_false, hgkI, dite_true]
          split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = (max (ν E) (ν Eᶜ)) ^ N := by
          rw [Finset.prod_const, Finset.smul_finset_def,
            Finset.card_image_of_injective _ (MulAction.injective g⁻¹), hIcard]
  have hsum_base : ∑ y : I → Bool, μ (baseCyl y) ≤ 1 := by
    have hm (y : I → Bool) : MeasurableSet (baseCyl y) :=
      MeasurableSet.pi (s := (I : Set G)) I.countable_toSet fun _ _ ↦ by
        dsimp only [tB]; split_ifs <;> first | exact hE | exact hE.compl | exact .univ
    have hpd : ((Finset.univ : Finset (I → Bool)) : Set (I → Bool)).PairwiseDisjoint baseCyl :=
      fun y₁ _ y₂ _ hne ↦ Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne <| funext fun ⟨k, hk⟩ ↦ by
        have hk₁ := h₁ k hk; have hk₂ := h₂ k hk; simp only [tB, hk, dite_true] at hk₁ hk₂
        cases hy₁ : y₁ ⟨k, hk⟩ <;> cases hy₂ : y₂ ⟨k, hk⟩ <;> simp_all
    rw [← measure_biUnion_finset hpd (fun y _ ↦ hm y)]; exact prob_le_one
  exact ((measure_mono hsub).trans (measure_iUnion_fintype_le _ _)).trans
    ((Finset.sum_le_sum fun y _ ↦ hdiag_le y).trans
      ((Finset.sum_mul _ _ _).symm.trans_le ((mul_le_mul_left hsum_base _).trans_eq (one_mul _))))

/-- **Essential freeness of generalized Bernoulli shifts**: for any countable infinite group `G` and
probability space `(K, ν)` admitting a measurable set `E` with `0 < ν E < 1`, the left shift action
`G ↷ (BernoulliShift G K, measure G ν)` is essentially free. -/
theorem isEssentiallyFree_of_exists_measure_lt_one {G K : Type*} [Group G] [Countable G]
    [Infinite G] [MeasurableSpace K] (ν : Measure K) [IsProbabilityMeasure ν]
    {E : Set K} (hE : MeasurableSet E) (hE0 : 0 < ν E) (hE1 : ν E < 1) :
    IsEssentiallyFree G (BernoulliShift G K) (measure G ν) :=
  isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero.mpr fun _ hg ↦
    measure_fixedBy_eq_zero_of_exists_measure_lt_one ν hE hE0 hE1 hg

/-- Identity-coordinate pullback partition `ω ↦ ω 1` on `BernoulliShift G K` induced by `P₀`. -/
noncomputable def coordPartition (G : Type*) {K : Type*} [One G]
    (P₀ : Finpartition (Set.univ : Set K)) : Finpartition (Set.univ : Set (BernoulliShift G K)) :=
  P₀.preimage (fun ω ↦ ω 1)

lemma coordPartition_def (G : Type*) {K : Type*} [One G] (P₀ : Finpartition (Set.univ : Set K)) :
    coordPartition G P₀ = P₀.preimage (fun ω ↦ ω 1) := rfl

/-- For any finite measurable partition `P₀` of `K` and finite subset `F ⊆ G`,
`H_{ν^{⊗ G}}((coordPartition G P₀)^F) = |F| * H_ν(P₀)`. -/
theorem partitionEntropy_groupRefinement_coordPartition {G K : Type*} [Group G] [MeasurableSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν] {P₀ : Finpartition (Set.univ : Set K)}
    (hP₀ : ∀ A ∈ P₀.parts, MeasurableSet A) (F : Finset G) :
    partitionEntropy (measure G ν) ((coordPartition G P₀).groupRefinement F) =
      (F.card : ℝ) * partitionEntropy ν P₀ := by
  classical
  have hpre_ne (A : Set K) (hA : A ∈ P₀.parts) :
      ((fun ω : BernoulliShift G K ↦ ω 1) ⁻¹' A) ≠ ∅ := by
    obtain ⟨k₀, hk₀⟩ := Set.ne_empty_iff_nonempty.mp (P₀.ne_bot hA)
    exact Set.ne_empty_iff_nonempty.mpr ⟨ofFn fun _ ↦ k₀, hk₀⟩
  have hpre_inj : Set.InjOn (fun A : Set K ↦ (fun ω : BernoulliShift G K ↦ ω 1) ⁻¹' A)
      (P₀.parts : Set (Set K)) := fun A₁ h₁ A₂ h₂ h12 ↦ by
    dsimp only at h12; by_contra hne
    obtain ⟨ω, hω⟩ := Set.ne_empty_iff_nonempty.mp (hpre_ne A₁ h₁)
    have hω₂ : ω ∈ (fun ω : BernoulliShift G K ↦ ω 1) ⁻¹' A₂ := h12 ▸ hω
    exact Set.disjoint_left.mp (P₀.disjoint h₁ h₂ hne) hω hω₂
  let ePart : P₀.parts ≃ (coordPartition G P₀).parts := Equiv.ofBijective
    (fun A ↦ ⟨(fun ω ↦ ω 1) ⁻¹' A.val, Finpartition.mem_parts_preimage_iff.mpr
      ⟨hpre_ne A.val A.property, A.val, A.property, rfl⟩⟩)
    ⟨fun A₁ A₂ h ↦ Subtype.ext (hpre_inj A₁.property A₂.property
        (congrArg Subtype.val h)), fun C ↦ by
      obtain ⟨_, A, hA, hCA⟩ := Finpartition.mem_parts_preimage_iff.mp C.property
      exact ⟨⟨A, hA⟩, Subtype.ext hCA⟩⟩
  let F' : Finset G := F.map ⟨Inv.inv, inv_injective⟩
  let eF : F ≃ F' := ⟨fun g ↦ ⟨g.val⁻¹, Finset.mem_map.mpr ⟨g.val, g.property, rfl⟩⟩,
    fun h ↦ ⟨h.val⁻¹, by obtain ⟨g, hg, e⟩ := Finset.mem_map.mp h.property; simpa [← e] using hg⟩,
    fun g ↦ Subtype.ext (inv_inv g.val), fun h ↦ Subtype.ext (inv_inv h.val)⟩
  let eMap : (F' → P₀.parts) ≃ (F → (coordPartition G P₀).parts) := Equiv.arrowCongr eF.symm ePart
  rw [partitionEntropy_def, sum_parts_groupRefinement (coordPartition G P₀) F _ (by simp),
    tsum_fintype, ← Fintype.sum_equiv eMap
      (fun u : F' → P₀.parts ↦ Real.negMulLog (∏ h : F', ν.real (u h).val)) _ fun u ↦ ?_]
  · have hw1 : ∑ A : P₀.parts, ν.real A.val = 1 := by
      have hsup : (⋃ A ∈ P₀.parts, A) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using P₀.sup_parts
      rw [Finset.sum_coe_sort P₀.parts (fun A ↦ ν.real A),
        ← measureReal_biUnion_finset (μ := ν) (f := fun A ↦ A) P₀.disjoint hP₀, hsup, Measure.real,
        measure_univ, ENNReal.toReal_one]
    rw [sum_negMulLog_prod hw1, Fintype.card_coe, Finset.card_map,
      Finset.sum_coe_sort P₀.parts (fun A ↦ Real.negMulLog (ν.real A)), ← partitionEntropy_def]
  · congr 1
    let t : G → Set K := fun h ↦ if hh : h ∈ F' then (u ⟨h, hh⟩).val else Set.univ
    have ht : ∀ h ∈ F', MeasurableSet (t h) := fun h hh ↦ by
      simp only [t, hh, dite_true]; exact hP₀ _ (u ⟨h, hh⟩).property
    have hmem_g (ω : BernoulliShift G K) (g : F) :
        ω ∈ (g.val • ·) ⁻¹' (eMap u g).val ↔ ω (g.val⁻¹) ∈ (u (eF g)).val := by
      rw [show (eMap u g).val = (fun ω' : BernoulliShift G K ↦ ω' 1) ⁻¹' (u (eF g)).val from rfl]
      change (g.val • ω) 1 ∈ (u (eF g)).val ↔ _; simp
    have hset : (⋂ g : F, (g.val • ·) ⁻¹' (eMap u g).val) =
        {ω : BernoulliShift G K | ∀ h ∈ F', ω h ∈ t h} := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, hmem_g, t]
      refine ⟨fun hω k hk ↦ ?_, fun hω g ↦ ?_⟩
      · have hstep := hω (eF.symm ⟨k, hk⟩); rw [eF.apply_symm_apply] at hstep
        have hinv : (eF.symm ⟨k, hk⟩).val⁻¹ = k := inv_inv k; simpa [hk, hinv] using hstep
      · have hstep := hω (eF g).val (eF g).property; have hh : (eF g).val ∈ F' := (eF g).property
        simp only [hh, ↓reduceDIte] at hstep; exact hstep
    rw [hset, Measure.real, measure_pi ν ht, ENNReal.toReal_prod,
      ← Finset.prod_attach F' (fun h ↦ (ν (t h)).toReal)]
    exact Finset.prod_congr rfl fun h _ ↦ by simp [t, h.property, Measure.real]

/-- The amenable dynamical partition entropy of `coordPartition G P₀` equals `H_ν(P₀)`. -/
theorem amenablePartitionEntropy_coordPartition {G K : Type*} [Group G] [MeasurableSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν] {P₀ : Finpartition (Set.univ : Set K)}
    (hP₀ : ∀ A ∈ P₀.parts, MeasurableSet A) :
    amenablePartitionEntropy G (measure G ν) (coordPartition G P₀) = partitionEntropy ν P₀ := by
  refine le_antisymm ?_ (le_amenablePartitionEntropy_iff.mpr fun F hF ↦ by
    rw [partitionEntropy_groupRefinement_coordPartition ν hP₀ F,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hF.card_pos.ne')])
  have hle := amenablePartitionEntropy_le_div (G := G) (μ := measure G ν)
    (coordPartition G P₀) (Finset.singleton_nonempty (1 : G))
  rwa [partitionEntropy_groupRefinement_coordPartition ν hP₀ {1}, Finset.card_singleton,
    Nat.cast_one, one_mul, div_one] at hle

/-- Every finite measurable partition `P₀` of `(K, ν)` bounds the amenable Kolmogorov–Sinai
entropy from below: `ENNReal.ofReal (H_ν(P₀)) ≤ h_{ν^{⊗ G}}(G ↷ Ω_G(K))`. -/
theorem ofReal_partitionEntropy_le_amenableKSEntropy {G K : Type*} [Group G] [MeasurableSpace K]
    (ν : Measure K) [IsProbabilityMeasure ν] {P₀ : Finpartition (Set.univ : Set K)}
    (hP₀ : ∀ A ∈ P₀.parts, MeasurableSet A) :
    ENNReal.ofReal (partitionEntropy ν P₀) ≤ amenableKSEntropy G (measure G ν) :=
  amenablePartitionEntropy_coordPartition (G := G) ν hP₀ ▸
    ofReal_amenablePartitionEntropy_le_amenableKSEntropy
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP₀ (measurable_eval 1))

/-- **Infinite amenable entropy over atomless standard Borel bases**: if `(K, ν)` is an atomless
standard Borel probability space, then `h_{ν^{⊗ G}}(G ↷ Ω_G(K)) = ⊤`. -/
theorem amenableKSEntropy_eq_top_of_nullSingletonClass {G K : Type*} [Group G]
    [MeasurableSpace K] [StandardBorelSpace K] (ν : Measure K)
    [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    amenableKSEntropy G (measure G ν) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (r : ℝ))
  obtain ⟨f, _, hf, _, _, _⟩ := Measure.exists_mpModNull_equiv_unitInterval ν
  obtain ⟨g, hg⟩ := Measure.exists_measurePreserving_from_unitInterval
    (uniformOn (Set.univ : Set (Fin (n + 1))))
  let T : K → Fin (n + 1) := g ∘ f
  have hT : MeasurePreserving T ν (uniformOn (Set.univ : Set (Fin (n + 1)))) := hg.comp hf
  let P_unif : Finpartition (Set.univ : Set (Fin (n + 1))) := Finpartition.ofFibers id
  have hP_meas : ∀ A ∈ P_unif.parts, MeasurableSet A :=
    fun _ ↦ Finpartition.measurableSet_of_mem_ofFibers measurable_id
  have hent : partitionEntropy ν (P_unif.preimage T) = Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [hT.partitionEntropy_preimage hP_meas, partitionEntropy_ofFibers]
    simpa [Fintype.card_fin] using shannonEntropy_uniformOn_univ (K := Fin (n + 1))
  have hlog_ge : (r : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_exp (r : ℝ) ▸
    Real.log_le_log (Real.exp_pos _) (hn.le.trans (by exact_mod_cast Nat.le_succ n))
  exact ENNReal.ofReal_coe_nnreal ▸ (ENNReal.ofReal_le_ofReal (hent ▸ hlog_ge)).trans
    (ofReal_partitionEntropy_le_amenableKSEntropy ν
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP_meas hT.measurable))

private lemma sum_parts_splitPartition {X M : Type*} [AddCommMonoid M] {E : Set X} (hne : E ≠ Eᶜ)
    (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (Finpartition.splitPartition (Set.univ : Set X) E).parts, g C = g E + g Eᶜ := by
  classical
  rw [Finpartition.parts_splitPartition, Set.univ_inter, ← Set.compl_eq_univ_sdiff,
    Set.bot_eq_empty]
  by_cases h0 : (∅ : Set X) ∈ ({E, Eᶜ} : Finset (Set X))
  · have hadd := Finset.add_sum_erase ({E, Eᶜ} : Finset (Set X)) g h0
    rw [hg, zero_add, Finset.sum_pair hne] at hadd; exact hadd
  · rw [Finset.erase_eq_of_notMem h0, Finset.sum_pair hne]

private lemma condPartitionEntropy_splitPartition_lt_of_forall_dist {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {B A : Set X}, MeasurableSet B → MeasurableSet A → μ.real (B ∆ A) < δ →
      condPartitionEntropy μ (Finpartition.splitPartition (Set.univ : Set X) B)
        (Finpartition.splitPartition (Set.univ : Set X) A) < ε := by
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_negMulLog.continuousOn :
      UniformContinuousOn Real.negMulLog (Set.Icc (0 : ℝ) 1)) (ε / 4) (by positivity)
  refine ⟨δ, hδ, fun {B A} hB hA hsd ↦ ?_⟩; classical
  let P := Finpartition.splitPartition (Set.univ : Set X) B
  let Q := Finpartition.splitPartition (Set.univ : Set X) A
  have hne (E : Set X) : E ≠ Eᶜ := fun h ↦ by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure μ; simpa using Set.ext_iff.mp h x
  have hmemIcc (E : Set X) : μ.real E ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ E)).trans_eq (by simp)⟩
  have hPA : partitionEntropy μ Q = Real.negMulLog (μ.real A) + Real.negMulLog (μ.real Aᶜ) := by
    rw [partitionEntropy_def]; exact sum_parts_splitPartition (hne A) _ (by simp)
  have hPBA : partitionEntropy μ (P ⊓ Q) =
      Real.negMulLog (μ.real (B ∩ A)) + Real.negMulLog (μ.real (B ∩ Aᶜ)) +
        Real.negMulLog (μ.real (Bᶜ ∩ A)) + Real.negMulLog (μ.real (Bᶜ ∩ Aᶜ)) := by
    have hdisj : ((P.parts ×ˢ Q.parts : Finset (Set X × Set X)) :
        Set (Set X × Set X)).PairwiseDisjoint (fun pq ↦ pq.1 ∩ pq.2) := fun pq₁ h₁ pq₂ h₂ h12 ↦ by
      rcases ne_or_eq pq₁.1 pq₂.1 with h1 | h1
      · exact (P.disjoint (mem_product.mp h₁).1 (mem_product.mp h₂).1 h1).mono
          Set.inter_subset_left Set.inter_subset_left
      · exact (Q.disjoint (mem_product.mp h₁).2 (mem_product.mp h₂).2
          fun h2 ↦ h12 (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right
    have hinner (E : Set X) : ∑ F ∈ Q.parts, Real.negMulLog (μ.real (E ∩ F)) =
        Real.negMulLog (μ.real (E ∩ A)) + Real.negMulLog (μ.real (E ∩ Aᶜ)) :=
      sum_parts_splitPartition (hne A) (fun F ↦ Real.negMulLog (μ.real (E ∩ F))) (by simp)
    rw [partitionEntropy_def, Finpartition.parts_inf, Set.bot_eq_empty,
      sum_erase_empty_image (P.parts ×ˢ Q.parts) _ hdisj _ (by simp), Finset.sum_product]
    simp_rw [hinner]; rw [sum_parts_splitPartition (hne B)
      (fun E ↦ Real.negMulLog (μ.real (E ∩ A)) + Real.negMulLog (μ.real (E ∩ Aᶜ))) (by simp)]
    ring
  have hsub_l : B \ A ⊆ B ∆ A := fun _ hx ↦ Or.inl hx
  have hsub_r : A \ B ⊆ B ∆ A := fun _ hx ↦ Or.inr hx
  have hd₁ : dist (μ.real (B ∩ A)) (μ.real A) < δ := Real.dist_eq _ _ ▸
    (abs_measureReal_sub_le_symmDiff (hB.inter hA) hA).trans_lt
      ((measureReal_mono (by intro x; simp [Set.mem_symmDiff]; tauto)).trans_lt hsd)
  have hd₂ : dist (μ.real (Bᶜ ∩ Aᶜ)) (μ.real Aᶜ) < δ := Real.dist_eq _ _ ▸
    (abs_measureReal_sub_le_symmDiff (hB.compl.inter hA.compl) hA.compl).trans_lt
      ((measureReal_mono (by intro x; simp [Set.mem_symmDiff]; tauto)).trans_lt hsd)
  have hd₃ : dist (μ.real (B ∩ Aᶜ)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono hsub_l).trans_lt hsd
  have hd₄ : dist (μ.real (Bᶜ ∩ A)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg, Set.inter_comm]
    exact (measureReal_mono hsub_r).trans_lt hsd
  have hm₁ := hmod _ (hmemIcc _) _ (hmemIcc _) hd₁; have hm₂ := hmod _ (hmemIcc _) _ (hmemIcc _) hd₂
  have hm₃ := hmod _ (hmemIcc _) 0 ⟨le_rfl, zero_le_one⟩ hd₃
  have hm₄ := hmod _ (hmemIcc _) 0 ⟨le_rfl, zero_le_one⟩ hd₄
  rw [Real.dist_eq] at hm₁ hm₂ hm₃ hm₄; rw [Real.negMulLog_zero, sub_zero] at hm₃ hm₄
  change condPartitionEntropy μ P Q < ε; rw [condPartitionEntropy_def, hPBA, hPA]
  linarith [le_abs_self (Real.negMulLog (μ.real (B ∩ A)) - Real.negMulLog (μ.real A)),
    le_abs_self (Real.negMulLog (μ.real (Bᶜ ∩ Aᶜ)) - Real.negMulLog (μ.real Aᶜ)),
    le_abs_self (Real.negMulLog (μ.real (B ∩ Aᶜ))),
    le_abs_self (Real.negMulLog (μ.real (Bᶜ ∩ A)))]

private lemma measurableSet_of_mem_finset_inf {α X : Type*} [MeasurableSpace X] (s : Finset α)
    (f : α → Finpartition (Set.univ : Set X))
    (hf : ∀ a ∈ s, ∀ B ∈ (f a).parts, MeasurableSet B) :
    ∀ E ∈ (s.inf f).parts, MeasurableSet E := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ hE ↦ (Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hE)) ▸ .univ
  | insert a s _ ih =>
    intro E hE; rw [Finset.inf_insert] at hE
    exact Finpartition.measurableSet_of_mem_inf (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) hE

private lemma condPartitionEntropy_inf_finset_le {α X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (s : Finset α)
    (f : α → Finpartition (Set.univ : Set X)) (hf : ∀ a ∈ s, ∀ B ∈ (f a).parts, MeasurableSet B)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ C ∈ P.parts, MeasurableSet C) :
    condPartitionEntropy μ (s.inf f) P ≤ ∑ a ∈ s, condPartitionEntropy μ (f a) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [condPartitionEntropy_eq_zero_of_le μ le_top]
  | insert a s has ih =>
    have hsM : ∀ b ∈ s, ∀ B ∈ (f b).parts, MeasurableSet B :=
      fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.inf_insert, Finset.sum_insert has]
    exact (condPartitionEntropy_inf_le_add (hf a (Finset.mem_insert_self a s))
      (measurableSet_of_mem_finset_inf s f hsM) hP).trans (add_le_add le_rfl (ih hsM))

/-- **Exact amenable Kolmogorov–Sinai entropy of finite-alphabet Bernoulli shifts**: when `G`
admits Følner sets and `(K, ν)` is a finite probability space with measurable singletons,
`h_{ν^{⊗ G}}(G ↷ Ω_G(K)) = ∑_{a : K} -ν({a}) log ν({a})`. -/
theorem amenableKSEntropy_eq_of_hasFoelnerSets {G K : Type*} [Group G]
    (hG : TauCeti.HasFoelnerSets G) [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (ν : Measure K) [IsProbabilityMeasure ν] :
    amenableKSEntropy G (measure G ν) =
      ENNReal.ofReal (∑ a : K, Real.negMulLog (ν.real {a})) := by
  classical
  let μ := measure G ν
  let bip : Set (BernoulliShift G K) → Finpartition (Set.univ : Set (BernoulliShift G K)) :=
    Finpartition.splitPartition Set.univ
  let Q₀ : Finpartition (Set.univ : Set K) := Finpartition.ofFibers (id : K → K)
  have hQ₀_meas : ∀ A ∈ Q₀.parts, MeasurableSet A :=
    fun _ ↦ Finpartition.measurableSet_of_mem_ofFibers measurable_id
  rw [← (by simpa [Q₀] using partitionEntropy_ofFibers ν (id : K → K) :
    partitionEntropy ν Q₀ = ∑ a : K, Real.negMulLog (ν.real {a}))]
  refine le_antisymm ?_ (ofReal_partitionEntropy_le_amenableKSEntropy ν hQ₀_meas)
  let Q : Finpartition (Set.univ : Set (BernoulliShift G K)) := coordPartition G Q₀
  have hQ_meas : ∀ C ∈ Q.parts, MeasurableSet C :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ₀_meas (measurable_eval 1)
  refine iSup₂_le fun R hR ↦ ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have huniv_ne : (Set.univ : Set (BernoulliShift G K)) ≠ ⊥ := fun h ↦
    let ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ; Set.eq_empty_iff_forall_notMem.mp h ω₀ trivial
  have hRcard_pos : (0 : ℝ) < R.parts.card := Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
  obtain ⟨δ, hδ, hcond_bip⟩ :=
    condPartitionEntropy_splitPartition_lt_of_forall_dist (μ := μ)
      (div_pos (half_pos hε) hRcard_pos)
  choose FB SB hSB_meas hSB_lt using fun B : R.parts ↦
    TauCeti.MeasureTheory.exists_cylinder_measure_symmDiff_lt
      (ρ := Measure.infinitePi fun _ : G ↦ ν) (hR B.val B.property).nullMeasurableSet
      (ENNReal.ofReal_pos.mpr hδ)
  let cylB (B : R.parts) : Set (BernoulliShift G K) := cylinder (FB B) (SB B)
  let T : Finset G := insert 1 (Finset.univ.biUnion FB)
  let S : Finset G := T.map ⟨Inv.inv, inv_injective⟩
  have hQS_meas : ∀ C ∈ (Q.groupRefinement S).parts, MeasurableSet C :=
    fun _ ↦ Q.measurableSet_of_mem_groupRefinement hQ_meas S
  have hQS_le_cyl (B : R.parts) : Q.groupRefinement S ≤ bip (cylB B) :=
    Finpartition.le_splitPartition_iff.mpr fun C hC ↦ by
      obtain ⟨ω₀, hω₀⟩ := Set.ne_empty_iff_nonempty.mp ((Q.groupRefinement S).ne_bot hC)
      have hrest_eq : ∀ ω ∈ C, (FB B).restrict ω = (FB B).restrict ω₀ :=
        fun ω hω ↦ funext fun i ↦ by
          have hhT : i.val ∈ T :=
            Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨B, mem_univ B, i.property⟩)
          obtain ⟨D, hD, hCD⟩ := Q.groupRefinement_le_preimage
            (Finset.mem_map.mpr ⟨i.val, hhT, rfl⟩ : i.val⁻¹ ∈ S) hC
          obtain ⟨_, E, hE, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hD
          obtain ⟨_, F₀, hF₀, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hE
          obtain ⟨k, rfl⟩ := Finpartition.mem_ofFibers_parts.mp hF₀
          exact (by simpa [inv_inv] using hCD hω : ω i.val = k).trans
            (by simpa [inv_inv] using hCD hω₀ : ω₀ i.val = k).symm
      by_cases hmem : ω₀ ∈ cylB B
      · exact Or.inl fun ω hω ↦ by change (FB B).restrict ω ∈ SB B; rwa [hrest_eq ω hω]
      · exact Or.inr (Set.disjoint_left.mpr fun ω hω hωB ↦ hmem (by
          change (FB B).restrict ω₀ ∈ SB B; rwa [← hrest_eq ω hω]))
  have hcond_lt : condPartitionEntropy μ R (Q.groupRefinement S) ≤ ε / 2 := by
    have hR_le : R.parts.inf bip ≤ R := fun C hC ↦ by
      obtain ⟨ω₀, hω₀⟩ := Set.ne_empty_iff_nonempty.mp ((R.parts.inf bip).ne_bot hC)
      obtain ⟨B₀, hB₀, hxB₀⟩ := Set.mem_sUnion.mp (by
        rw [← Finset.sup_id_set_eq_sUnion, R.sup_parts]; exact Set.mem_univ ω₀)
      obtain ⟨D, hD, hCD⟩ := (Finset.inf_le hB₀ : R.parts.inf bip ≤ bip B₀) hC
      rw [Finpartition.parts_splitPartition, Set.univ_inter, ← Set.compl_eq_univ_sdiff,
        Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hD
      exact hD.2.elim (fun hDB ↦ ⟨B₀, hB₀, hDB ▸ hCD⟩) fun hDB ↦ ((hDB ▸ hCD) hω₀ hxB₀).elim
    have hbipM : ∀ B ∈ R.parts, ∀ D ∈ (bip B).parts, MeasurableSet D :=
      fun B hB _ ↦ Finpartition.measurableSet_of_mem_splitPartition MeasurableSet.univ (hR B hB)
    have hle₁ : condPartitionEntropy μ R (Q.groupRefinement S) ≤
        condPartitionEntropy μ (R.parts.inf bip) (Q.groupRefinement S) :=
      sub_le_sub_right (partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf
        (measurableSet_of_mem_finset_inf R.parts bip hbipM) hQS_meas)
        (inf_le_inf_right _ hR_le)) _
    have hle₂ := condPartitionEntropy_inf_finset_le (μ := μ) R.parts bip hbipM hQS_meas
    have hle₃ : ∑ B ∈ R.parts, condPartitionEntropy μ (bip B) (Q.groupRefinement S) ≤ ε / 2 := by
      rw [← Finset.sum_coe_sort R.parts]
      refine (Finset.sum_le_sum fun B _ ↦ ?_).trans_eq (by
        rw [Finset.sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
          mul_div_cancel₀ _ hRcard_pos.ne'])
      exact (condPartitionEntropy_mono_right (hbipM B.val B.property) hQS_meas (hQS_le_cyl B)).trans
        (hcond_bip (hR B.val B.property) (hSB_meas B).cylinder
          (symmDiff_comm (cylB B) B.val ▸ ENNReal.toReal_lt_of_lt_ofReal (hSB_lt B))).le
    linarith
  let H₀ : ℝ := partitionEntropy ν Q₀
  have hH₀_nn : 0 ≤ H₀ := partitionEntropy_nonneg Q₀
  let η : ℝ := (ε / 2) / (((S.card : ℝ) + 1) * (H₀ + 1))
  obtain ⟨F, hFne, hFoel⟩ := (TauCeti.hasFoelnerSets_iff.mp hG) S η (by positivity)
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hFne.card_pos
  have hSF_sub : S * F ⊆ F ∪ S.biUnion (fun s ↦ (s • F) ∆ F) := fun x hx ↦ by
    obtain ⟨s, hs, f, hf, rfl⟩ := Finset.mem_mul.mp hx
    exact if hxF : s * f ∈ F then Finset.mem_union_left _ hxF else Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨s, hs,
        Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_smul_finset.mpr ⟨f, hf, rfl⟩, hxF⟩)⟩)
  have hSF_card : ((S * F).card : ℝ) ≤ (1 + (S.card : ℝ) * η) * (F.card : ℝ) := by
    have hnat : (S * F).card ≤ F.card + ∑ s ∈ S, ((s • F) ∆ F).card :=
      (Finset.card_le_card hSF_sub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
    exact ((Nat.cast_le.mpr hnat).trans (by
      push_cast; exact add_le_add le_rfl (Finset.sum_le_sum fun s hs ↦ (hFoel s hs).le))).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hSH_le : (S.card : ℝ) * η * H₀ ≤ ε / 2 := by
    have hnum_le : (S.card : ℝ) * H₀ ≤ ((S.card : ℝ) + 1) * (H₀ + 1) :=
      mul_le_mul (by linarith) (by linarith) hH₀_nn (by positivity)
    rw [show (S.card : ℝ) * η * H₀ =
      (ε / 2) * (((S.card : ℝ) * H₀) / (((S.card : ℝ) + 1) * (H₀ + 1))) by dsimp only [η]; ring]
    exact (mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hnum_le (by positivity))
      (by positivity)).trans_eq (mul_one _)
  have hRF_le : partitionEntropy μ (R.groupRefinement F) ≤ (F.card : ℝ) * (H₀ + ε) :=
    (partitionEntropy_groupRefinement_le_add hQS_meas hR F).trans <|
      (add_le_add (partitionEntropy_anti
          (fun _ ↦ Q.measurableSet_of_mem_groupRefinement hQ_meas (S * F))
          (Q.groupRefinement_mul_le S F))
        (mul_le_mul_of_nonneg_left hcond_lt hF_pos.le)).trans <| by
        rw [partitionEntropy_groupRefinement_coordPartition ν hQ₀_meas (S * F)]
        exact (add_le_add (mul_le_mul_of_nonneg_right hSF_card hH₀_nn) le_rfl).trans <| by
          rw [show (1 + (S.card : ℝ) * η) * (F.card : ℝ) * H₀ + (F.card : ℝ) * (ε / 2) =
            (F.card : ℝ) * (H₀ + (S.card : ℝ) * η * H₀ + ε / 2) by ring]
          exact mul_le_mul_of_nonneg_left (by linarith) hF_pos.le
  exact (amenablePartitionEntropy_le_div (G := G) (μ := μ) R hFne).trans
    ((div_le_iff₀ hF_pos).mpr (by rwa [mul_comm]))

/-- Over a group `G` admitting Følner sets, the uniform Bernoulli shift on a finite nonempty
discrete alphabet `K` has amenable Kolmogorov–Sinai entropy `log |K|`. -/
theorem amenableKSEntropy_uniformOn_eq_log_card {G K : Type*} [Group G]
    (hG : TauCeti.HasFoelnerSets G) [Fintype K] [Nonempty K] [MeasurableSpace K]
    [DiscreteMeasurableSpace K] :
    amenableKSEntropy G (measure G (uniformOn (Set.univ : Set K))) =
      ENNReal.ofReal (Real.log (Fintype.card K)) := by
  rw [amenableKSEntropy_eq_of_hasFoelnerSets hG (uniformOn (Set.univ : Set K)),
    shannonEntropy_uniformOn_univ]

end BernoulliShift
end MulAction

namespace MeasureTheory

/-- For every `n ≥ 2` and `0 ≤ r ≤ log n`, there exists a probability measure `ν` on `Fin n` with
Shannon entropy `r` such that `0 < ν {0} < 1` whenever `0 < r`. -/
theorem exists_probabilityMeasure_fin_shannonEntropy_eq {n : ℕ} (hn : 2 ≤ n) {r : ℝ}
    (hr0 : 0 ≤ r) (hrn : r ≤ Real.log n) :
    ∃ (ν : Measure (Fin n)) (_ : IsProbabilityMeasure ν),
      (∑ i : Fin n, Real.negMulLog (ν.real {i})) = r ∧
      (0 < r → 0 < ν {⟨0, by omega⟩} ∧ ν {⟨0, by omega⟩} < 1) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_gt_one : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  let p (t : ℝ) (i : Fin n) : ℝ := if i = i₀ then 1 - t + t / (n : ℝ) else t / (n : ℝ)
  have hp_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) : 0 ≤ p t i := by
    dsimp only [p]; split_ifs <;> linarith [ht.1, ht.2, div_nonneg ht.1 hn_pos.le]
  have hp_sum (t : ℝ) : ∑ i : Fin n, p t i = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      Finset.sum_congr (g := fun _ ↦ t / (n : ℝ)) rfl fun i hi ↦ by
        simp [p, Finset.ne_of_mem_erase hi],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [p, ↓reduceIte, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    field_simp [hn_pos.ne']; ring
  let Φ (t : ℝ) : ℝ := ∑ i : Fin n, Real.negMulLog (p t i)
  have hΦ_cont : Continuous Φ := Finset.univ.induction_on
    (motive := fun s ↦ Continuous fun t ↦ ∑ i ∈ s, Real.negMulLog (p t i))
    (by simpa using continuous_const) fun i s hi ih ↦ by
      simp_rw [Finset.sum_insert hi]
      exact (Real.continuous_negMulLog.comp (by dsimp only [p]; split_ifs <;> fun_prop)).add ih
  have hΦ0 : Φ 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by dsimp only [p]; split_ifs <;> simp
  have hΦ1 : Φ 1 = Real.log n := by
    have hpt (i : Fin n) : p 1 i = (n : ℝ)⁻¹ := by dsimp only [p]; split_ifs <;> ring
    simp_rw [Φ, hpt, Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  obtain ⟨t, htIcc, hΦt⟩ := intermediate_value_Icc zero_le_one hΦ_cont.continuousOn
    (by rw [hΦ0, hΦ1]; exact ⟨hr0, hrn⟩)
  let ν : Measure (Fin n) := Measure.sum fun i : Fin n ↦ ENNReal.ofReal (p t i) • Measure.dirac i
  have hν_apply (s : Set (Fin n)) :
      ν s = ∑ i : Fin n, ENNReal.ofReal (p t i) * Measure.dirac i s := by
    rw [Measure.sum_apply _ (DiscreteMeasurableSpace.forall_measurableSet s), tsum_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_apply, smul_eq_mul]
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [hν_apply Set.univ]
    simp_rw [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp_nonneg htIcc i), hp_sum t, ENNReal.ofReal_one]⟩
  have hν_sing (j : Fin n) : ν {j} = ENNReal.ofReal (p t j) := by
    rw [hν_apply {j}, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; rw [Measure.dirac_apply' i (.singleton j),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hij), mul_zero]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hν_real (j : Fin n) : ν.real {j} = p t j := by
    rw [Measure.real, hν_sing j, ENNReal.toReal_ofReal (hp_nonneg htIcc j)]
  refine ⟨ν, hν_prob, by simp_rw [hν_real]; exact hΦt, fun hr_pos ↦ ?_⟩
  have ht_pos : 0 < t :=
    lt_of_le_of_ne htIcc.1 (Ne.symm fun ht0 ↦ by rw [ht0, hΦ0] at hΦt; linarith)
  rw [hν_sing i₀]
  exact ⟨ENNReal.ofReal_pos.mpr (by simp [p]; linarith [htIcc.2, div_pos ht_pos hn_pos]),
    ENNReal.ofReal_lt_one.mpr (by simp [p]; linarith [div_lt_self ht_pos hn_gt_one])⟩

/-- For every `r > 0`, there exists a probability measure `ν` on `Bool` with `0 < ν {true} < 1`
such that `0 < 2 * ∑_{b : Bool} -ν({b}) log ν({b}) ≤ r`. -/
theorem exists_probabilityMeasure_bool_two_mul_shannonEntropy_le {r : ℝ} (hr : 0 < r) :
    ∃ (ν : Measure Bool) (_ : IsProbabilityMeasure ν),
      0 < ν {true} ∧ ν {true} < 1 ∧
      0 < 2 * (∑ b : Bool, Real.negMulLog (ν.real {b})) ∧
      2 * (∑ b : Bool, Real.negMulLog (ν.real {b})) ≤ r := by
  let r' : ℝ := min (r / 2) (Real.log 2)
  have hr'_pos : 0 < r' := lt_min (half_pos hr) (Real.log_pos one_lt_two)
  obtain ⟨ν₂, _, hsum, h01⟩ :=
    exists_probabilityMeasure_fin_shannonEntropy_eq (n := 2) le_rfl hr'_pos.le (by simp [r'])
  let e : Fin 2 ≃ Bool := ⟨fun i ↦ i == 0, fun b ↦ if b then 0 else 1,
    fun i ↦ by fin_cases i <;> rfl, fun b ↦ by cases b <;> rfl⟩
  let ν : Measure Bool := ν₂.map e
  have hmeas_e : Measurable e := measurable_of_finite e
  have hprob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hmeas_e .univ, Set.preimage_univ, measure_univ]⟩
  have hsing (b : Bool) : ν {b} = ν₂ {e.symm b} := by
    rw [Measure.map_apply hmeas_e (.singleton b)]; congr 1; ext i; simp [Equiv.eq_symm_apply]
  have hent : ∑ b : Bool, Real.negMulLog (ν.real {b}) = r' := by
    rw [← Equiv.sum_comp e]; refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum
    rw [Measure.real, hsing (e i), e.symm_apply_apply, Measure.real]
  have ⟨h0_pos, h0_lt⟩ := h01 hr'_pos
  have htrue : ν {true} = ν₂ {⟨0, by omega⟩} := hsing true
  exact ⟨ν, hprob, htrue ▸ h0_pos, htrue ▸ h0_lt, by rw [hent]; linarith,
    by rw [hent]; linarith [min_le_left (r / 2) (Real.log 2)]⟩

end MeasureTheory
