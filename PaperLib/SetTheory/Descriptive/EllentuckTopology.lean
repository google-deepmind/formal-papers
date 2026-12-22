module

public import PaperLib.SetTheory.Descriptive.BorelHierarchy
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# The Space `[ℕ]^∞`, Cylinders, Shift Map, Ramsey Cubes, and the Ellentuck Topology

This module develops the topological, Borel, and combinatorial foundations of
`Descriptive.InfSubNat` (`[ℕ]^∞`, infinite subsets of `ℕ`) together with the Ellentuck topology:
1. `Descriptive.InfSubNat` with the subspace topology and Borel `σ`-algebra induced from `ℕ → Bool`
   via `InfSubNat.toCantor`, its `G_δ` (`Π⁰_2`) range characterization, and its `PolishSpace`,
   `BorelSpace`, and `StandardBorelSpace` instances.
2. Strictly increasing enumeration `InfSubNat.enum`, `InfSubNat.min`, `InfSubNat.ofStrictMono`,
   continuity, `Descriptive.IsNatInitialSegment`, `InfSubNat.initialFinset`, and clopen cylinders
   `Descriptive.infSubCylinder` generating the topology and Borel `σ`-algebra.
3. Shift map `Descriptive.shiftMap`, `InfSubNat.IsShiftInvariant`, `Descriptive.shiftMapRestrict`,
   classical parity `2`-coloring `Descriptive.shiftTailParityColor`, and closed shift-invariant
   Ramsey cubes `Descriptive.infSubCube`.
4. Separation `Descriptive.FinsetLtInfSub` (`s < Y`), tails `InfSubNat.dropUpTo` /
   `InfSubNat.dropFinset`, `InfSubNat.appendFinset`, Mathias/Ellentuck sets
   `Descriptive.ellentuckSet` (`[s, Y]`), and `InfSubNat.ellentuckTopology` (clopen basis, strictly
   finer than the Polish topology).

## Main declarations

- `Descriptive.InfSubNat`, `Descriptive.InfSubNat.toCantor`,
  `Descriptive.InfSubNat.isGδ_range_toCantor`,
  `Descriptive.InfSubNat.isBoldfacePi0_two_range_toCantor`,
  `Descriptive.InfSubNat.instPolishSpace`, `Descriptive.InfSubNat.instBorelSpace`,
  `Descriptive.InfSubNat.instStandardBorelSpace`
- `Descriptive.InfSubNat.enum`, `Descriptive.InfSubNat.min`, `Descriptive.InfSubNat.ofStrictMono`,
  `Descriptive.InfSubNat.continuous_enum`, `Descriptive.InfSubNat.continuous_min`,
  `Descriptive.IsNatInitialSegment`, `Descriptive.InfSubNat.initialFinset`,
  `Descriptive.infSubCylinder`, `Descriptive.isClopen_infSubCylinder`,
  `Descriptive.isTopologicalBasis_range_infSubCylinder`,
  `Descriptive.borel_infSubNat_eq_generateFrom_range_infSubCylinder`
- `Descriptive.shiftMap`, `Descriptive.InfSubNat.IsShiftInvariant`, `Descriptive.shiftMapRestrict`,
  `Descriptive.shiftTailParityColor`, `Descriptive.infSubCube`, `Descriptive.isClosed_infSubCube`
- `Descriptive.FinsetLtInfSub`, `Descriptive.InfSubNat.dropUpTo`,
  `Descriptive.InfSubNat.dropFinset`, `Descriptive.InfSubNat.appendFinset`,
  `Descriptive.ellentuckSet`, `Descriptive.InfSubNat.ellentuckBasis`,
  `Descriptive.InfSubNat.ellentuckTopology`,
  `Descriptive.InfSubNat.isTopologicalBasis_ellentuckBasis`,
  `Descriptive.InfSubNat.isClopen_ellentuckTopology_ellentuckSet`,
  `Descriptive.InfSubNat.ellentuckTopology_lt_instTopologicalSpace`
-/

@[expose] public section

namespace Descriptive

open PaperLib.Descriptive

section InfSubNatSpace

open Topology

/-- The space `[ℕ]^∞` of all infinite subsets of `ℕ`. -/
@[ext]
structure InfSubNat where
  /-- The underlying infinite subset of `ℕ`. -/
  carrier : Set ℕ
  /-- Proof that the underlying subset of `ℕ` is infinite. -/
  infinite' : carrier.Infinite

namespace InfSubNat

/-- `SetLike` instance identifying `X : InfSubNat` with its underlying set `(X : Set ℕ)`. -/
instance instSetLike : SetLike InfSubNat ℕ where
  coe := InfSubNat.carrier
  coe_injective X Y h := by cases X; cases Y; congr

/-- Partial order on `InfSubNat` given by subset inclusion `(X : Set ℕ) ⊆ (Y : Set ℕ)`. -/
instance instPartialOrder : PartialOrder InfSubNat :=
  PartialOrder.lift (fun X : InfSubNat ↦ (X : Set ℕ)) SetLike.coe_injective

@[simp, grind =] lemma mem_carrier {X : InfSubNat} {n : ℕ} : n ∈ X.carrier ↔ n ∈ X := Iff.rfl

@[simp, grind =] lemma coe_mk (s : Set ℕ) (hs : s.Infinite) : (mk s hs : Set ℕ) = s := rfl

@[simp, grind =] lemma mem_mk {s : Set ℕ} {hs : s.Infinite} {n : ℕ} : n ∈ mk s hs ↔ n ∈ s := Iff.rfl

@[simp, grind =] lemma le_iff_subset {X Y : InfSubNat} : X ≤ Y ↔ (↑X : Set ℕ) ⊆ ↑Y := Iff.rfl

/-- The underlying set of any `X : InfSubNat` is infinite. -/
lemma infinite (X : InfSubNat) : (↑X : Set ℕ).Infinite := X.infinite'

/-- The underlying set of any `X : InfSubNat` is nonempty. -/
lemma nonempty (X : InfSubNat) : (↑X : Set ℕ).Nonempty := X.infinite.nonempty

/-- The full set `Set.univ` as an element of `InfSubNat`. -/
def univ : InfSubNat := ⟨Set.univ, Set.infinite_univ⟩

lemma univ_def : univ = ⟨Set.univ, Set.infinite_univ⟩ := rfl

@[simp, grind =] lemma coe_univ : (↑univ : Set ℕ) = Set.univ := rfl

@[simp, grind .] lemma mem_univ (n : ℕ) : n ∈ univ := Set.mem_univ n

/-- The infinite tail `{k : ℕ | m ≤ k}` as an element of `InfSubNat`. -/
def Ici (m : ℕ) : InfSubNat := ⟨Set.Ici m, Set.Ici_infinite m⟩

lemma Ici_def (m : ℕ) : Ici m = ⟨Set.Ici m, Set.Ici_infinite m⟩ := rfl

@[simp, grind =] lemma coe_Ici (m : ℕ) : (↑(Ici m) : Set ℕ) = Set.Ici m := rfl

@[simp, grind =] lemma mem_Ici {m n : ℕ} : n ∈ Ici m ↔ m ≤ n := Set.mem_Ici

/-- Default element of `InfSubNat`, given by `InfSubNat.univ`. -/
instance instInhabited : Inhabited InfSubNat := ⟨univ⟩

/-- `InfSubNat` is nontrivial, witnessed by `InfSubNat.univ` and `InfSubNat.Ici 1`. -/
instance instNontrivial : Nontrivial InfSubNat :=
  ⟨⟨univ, Ici 1, fun h ↦ by simpa using (h ▸ mem_univ 0 : 0 ∈ Ici 1)⟩⟩

/-- The characteristic function embedding `InfSubNat → (ℕ → Bool)` mapping `X` to
`n ↦ decide (n ∈ X)`. -/
noncomputable def toCantor (X : InfSubNat) : ℕ → Bool := by classical exact fun n ↦ decide (n ∈ X)

lemma toCantor_def (X : InfSubNat) : X.toCantor = (by classical exact fun n ↦ decide (n ∈ X)) := rfl

@[simp, grind =]
lemma toCantor_eq_true_iff (X : InfSubNat) (n : ℕ) : X.toCantor n = true ↔ n ∈ X := by
  classical simp [toCantor]

@[simp, grind =]
lemma toCantor_eq_false_iff (X : InfSubNat) (n : ℕ) : X.toCantor n = false ↔ n ∉ X := by
  classical simp [toCantor]

/-- `InfSubNat.toCantor` is injective. -/
lemma injective_toCantor : Function.Injective toCantor := fun _ _ h ↦
  SetLike.ext fun n ↦ by simpa [← toCantor_eq_true_iff] using congrFun h n

/-- Subspace topology on `InfSubNat` induced from Cantor space `ℕ → Bool` via `toCantor`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace InfSubNat :=
  TopologicalSpace.induced toCantor inferInstance

/-- Borel measurable space on `InfSubNat`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace InfSubNat := borel InfSubNat

/-- `InfSubNat` is a `BorelSpace` with respect to its induced Cantor topology. -/
instance instBorelSpace : BorelSpace InfSubNat := ⟨rfl⟩

lemma isInducing_toCantor : IsInducing toCantor := ⟨rfl⟩

/-- `InfSubNat.toCantor` is a topological embedding into `ℕ → Bool`. -/
lemma isEmbedding_toCantor : IsEmbedding toCantor := ⟨isInducing_toCantor, injective_toCantor⟩

@[continuity, fun_prop]
lemma continuous_toCantor : Continuous toCantor := isInducing_toCantor.continuous

@[fun_prop] lemma measurable_toCantor : Measurable toCantor := continuous_toCantor.measurable

@[continuity, fun_prop]
lemma continuous_toCantor_apply (n : ℕ) : Continuous (fun X : InfSubNat ↦ X.toCantor n) :=
  (continuous_apply n).comp continuous_toCantor

/-- For each `n : ℕ`, `{X : InfSubNat | n ∈ X}` is clopen. -/
lemma isClopen_setOf_mem (n : ℕ) : IsClopen {X : InfSubNat | n ∈ X} := by
  simpa [Set.preimage] using
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_toCantor_apply n)

lemma isOpen_setOf_mem (n : ℕ) : IsOpen {X : InfSubNat | n ∈ X} := (isClopen_setOf_mem n).isOpen

lemma isClosed_setOf_mem (n : ℕ) : IsClosed {X : InfSubNat | n ∈ X} :=
  (isClopen_setOf_mem n).isClosed

lemma isClopen_setOf_notMem (n : ℕ) : IsClopen {X : InfSubNat | n ∉ X} :=
  (isClopen_setOf_mem n).compl

/-- Continuity into `InfSubNat` via coordinatewise continuity of `toCantor`. -/
lemma continuous_iff_forall_continuous_toCantor {α : Type*} [TopologicalSpace α]
    {f : α → InfSubNat} :
    Continuous f ↔ ∀ n : ℕ, Continuous (fun a ↦ (f a).toCantor n) :=
  isInducing_toCantor.continuous_iff.trans continuous_pi_iff

lemma measurableSpace_eq_comap_toCantor :
    instMeasurableSpace =
      MeasurableSpace.comap toCantor (inferInstance : MeasurableSpace (ℕ → Bool)) := by
  rw [instMeasurableSpace, borel_comap, ← BorelSpace.measurable_eq (α := ℕ → Bool)]

/-- Measurability into `InfSubNat` via coordinatewise measurability of `toCantor`. -/
lemma measurable_iff_forall_measurable_toCantor {α : Type*} [MeasurableSpace α]
    {f : α → InfSubNat} :
    Measurable f ↔ ∀ n : ℕ, Measurable (fun a ↦ (f a).toCantor n) := by
  refine ⟨fun hf n ↦ ((continuous_apply n).measurable.comp measurable_toCantor).comp hf,
    fun h ↦ Measurable.of_comap_le ?_⟩
  rw [measurableSpace_eq_comap_toCantor, MeasurableSpace.comap_comp]
  exact (measurable_pi_iff.mpr h).comap_le

/-- `Set.range toCantor` consists of sequences taking `true` infinitely often. -/
theorem range_toCantor_eq_iInter_iUnion :
    Set.range toCantor = ⋂ m : ℕ, ⋃ n : {n : ℕ // m ≤ n}, {x : ℕ → Bool | x n.val = true} := by
  ext x
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨X, rfl⟩ m
    obtain ⟨n, hnX, hmn⟩ := X.infinite.exists_gt m
    exact ⟨n, hmn.le, (toCantor_eq_true_iff X n).mpr hnX⟩
  · have hinf : {n : ℕ | x n = true}.Infinite := Set.infinite_iff_exists_gt.mpr fun m ↦
      let ⟨n, hmn, hxn⟩ := hx (m + 1); ⟨n, hxn, hmn⟩
    exact ⟨⟨{n : ℕ | x n = true}, hinf⟩, funext fun n ↦ by cases hxn : x n <;> simp [hxn]⟩

/-- The image of `InfSubNat.toCantor` is a `G_δ` subset of Cantor space `ℕ → Bool`. -/
theorem isGδ_range_toCantor : IsGδ (Set.range toCantor) := by
  rw [range_toCantor_eq_iInter_iUnion]
  refine IsGδ.iInter fun m ↦ (isOpen_iUnion fun n ↦ ?_).isGδ
  exact (isOpen_discrete ({true} : Set Bool)).preimage
    (continuous_apply (A := fun _ : ℕ ↦ Bool) n.val)

/-- `Set.range toCantor` belongs to the boldface Borel class `Π⁰_2` on `ℕ → Bool`. -/
theorem isBoldfacePi0_two_range_toCantor : IsBoldfacePi0 2 (Set.range toCantor) :=
  isBoldfacePi0_two_iff_isGδ.mpr isGδ_range_toCantor

/-- `InfSubNat` is a Polish space, deduced from Alexandrov's theorem (`IsGδ.polishSpace`) on
`Set.range toCantor` inside `ℕ → Bool`. -/
instance instPolishSpace : PolishSpace InfSubNat := by
  have : PolishSpace (Set.range toCantor) := isGδ_range_toCantor.polishSpace
  exact isEmbedding_toCantor.toHomeomorph.isClosedEmbedding.polishSpace

/-- `InfSubNat` is a standard Borel space. -/
instance instStandardBorelSpace : StandardBorelSpace InfSubNat := inferInstance

/-- `InfSubNat` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space InfSubNat := isEmbedding_toCantor.t2Space

/-- `InfSubNat` is totally disconnected. -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace InfSubNat :=
  isEmbedding_toCantor.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace (Set.range toCantor))

/-- `InfSubNat` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology InfSubNat :=
  isInducing_toCantor.secondCountableTopology

end InfSubNat

end InfSubNatSpace

section EnumerationAndInitialSegments

open TopologicalSpace

namespace InfSubNat

/-- Strictly increasing enumeration `X.enum : ℕ → ℕ` sending `i` to the `i`-th element of `X`
(`Nat.nth`). -/
noncomputable def enum (X : InfSubNat) (i : ℕ) : ℕ := Nat.nth (· ∈ X) i

lemma enum_def (X : InfSubNat) (i : ℕ) : X.enum i = Nat.nth (· ∈ X) i := rfl

/-- `X.enum` is strictly increasing. -/
theorem strictMono_enum (X : InfSubNat) : StrictMono X.enum := Nat.nth_strictMono X.infinite

lemma monotone_enum (X : InfSubNat) : Monotone X.enum := X.strictMono_enum.monotone

lemma enum_injective (X : InfSubNat) : Function.Injective X.enum := X.strictMono_enum.injective

@[simp, grind =] lemma enum_lt_enum (X : InfSubNat) {i j : ℕ} : X.enum i < X.enum j ↔ i < j :=
  X.strictMono_enum.lt_iff_lt

@[simp, grind =] lemma enum_le_enum (X : InfSubNat) {i j : ℕ} : X.enum i ≤ X.enum j ↔ i ≤ j :=
  X.strictMono_enum.le_iff_le

@[simp, grind =] lemma enum_eq_enum (X : InfSubNat) {i j : ℕ} : X.enum i = X.enum j ↔ i = j :=
  X.enum_injective.eq_iff

lemma le_enum (X : InfSubNat) (i : ℕ) : i ≤ X.enum i := X.strictMono_enum.id_le i

/-- The range of `X.enum` is `(X : Set ℕ)`. -/
@[simp, grind =] theorem range_enum (X : InfSubNat) : Set.range X.enum = (↑X : Set ℕ) :=
  Nat.range_nth_of_infinite X.infinite

@[simp, grind .] theorem enum_mem (X : InfSubNat) (i : ℕ) : X.enum i ∈ X :=
  Nat.nth_mem_of_infinite X.infinite i

lemma mem_iff_exists_enum_eq (X : InfSubNat) {n : ℕ} : n ∈ X ↔ ∃ i : ℕ, X.enum i = n := by
  rw [← SetLike.mem_coe, ← X.range_enum, Set.mem_range]

lemma ext_enum {X Y : InfSubNat} (h : ∀ i : ℕ, X.enum i = Y.enum i) : X = Y :=
  SetLike.ext' (by rw [← X.range_enum, ← Y.range_enum, funext h])

lemma le_enum_of_lt_enum_succ {X : InfSubNat} {i n : ℕ} (h : n < X.enum (i + 1)) (hn : n ∈ X) :
    n ≤ X.enum i := Nat.le_nth_of_lt_nth_succ h hn

lemma setOf_mem_and_lt_enum_eq_image_Iio (X : InfSubNat) (k : ℕ) :
    {n : ℕ | n ∈ X ∧ n < X.enum k} = X.enum '' Set.Iio k := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio, X.mem_iff_exists_enum_eq]
  exact ⟨fun ⟨⟨i, hi⟩, hlt⟩ ↦ ⟨i, X.enum_lt_enum.mp (hi.symm ▸ hlt), hi⟩,
    fun ⟨i, hik, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ X.enum_lt_enum.mpr hik⟩⟩

/-- The minimum element `X.min = X.enum 0` of `X : InfSubNat`. -/
noncomputable def min (X : InfSubNat) : ℕ := X.enum 0

lemma min_eq_enum_zero (X : InfSubNat) : X.min = X.enum 0 := rfl

@[simp, grind .] theorem min_mem (X : InfSubNat) : X.min ∈ X := X.enum_mem 0

/-- Every element `n ∈ X` is bounded below by `X.min`. -/
theorem min_le (X : InfSubNat) {n : ℕ} (hn : n ∈ X) : X.min ≤ n := by
  obtain ⟨i, rfl⟩ := X.mem_iff_exists_enum_eq.mp hn
  exact X.enum_le_enum.mpr (Nat.zero_le i)

/-- Construct an `InfSubNat` from a strictly increasing sequence `f : ℕ → ℕ`. -/
def ofStrictMono (f : ℕ → ℕ) (hf : StrictMono f) : InfSubNat :=
  ⟨Set.range f, Set.infinite_range_of_injective hf.injective⟩

lemma ofStrictMono_def (f : ℕ → ℕ) (hf : StrictMono f) :
    ofStrictMono f hf = ⟨Set.range f, Set.infinite_range_of_injective hf.injective⟩ := rfl

@[simp, grind =] lemma coe_ofStrictMono (f : ℕ → ℕ) (hf : StrictMono f) :
    (ofStrictMono f hf : Set ℕ) = Set.range f := rfl

@[simp, grind =] lemma mem_ofStrictMono {f : ℕ → ℕ} {hf : StrictMono f} {n : ℕ} :
    n ∈ ofStrictMono f hf ↔ n ∈ Set.range f := Iff.rfl

@[simp, grind =]
theorem enum_ofStrictMono (f : ℕ → ℕ) (hf : StrictMono f) : (ofStrictMono f hf).enum = f :=
  ((ofStrictMono f hf).strictMono_enum.range_inj_of_wellFoundedLT hf).mp (range_enum _)

@[simp, grind =]
lemma ofStrictMono_enum (X : InfSubNat) : ofStrictMono X.enum X.strictMono_enum = X :=
  SetLike.ext' (by simp)

lemma continuous_count_toCantor (k : ℕ) :
    Continuous (fun X : InfSubNat ↦ Nat.count (fun m ↦ X.toCantor m = true) k) := by
  induction k with
  | zero => simpa only [Nat.count_zero] using continuous_const
  | succ k ih =>
    simp only [Nat.count_succ]
    exact ih.add ((continuous_of_discreteTopology
      (f := fun b : Bool ↦ if b = true then 1 else 0)).comp (continuous_toCantor_apply k))

lemma enum_eq_iff_mem_and_count_eq (X : InfSubNat) (i k : ℕ) :
    X.enum i = k ↔ k ∈ X ∧ Nat.count (fun m ↦ X.toCantor m = true) k = i := by
  classical
  have hcount : Nat.count (fun m ↦ X.toCantor m = true) k = Nat.count (· ∈ X) k :=
    le_antisymm (Nat.count_mono_left fun m _ hm ↦ (toCantor_eq_true_iff X m).mp hm)
      (Nat.count_mono_left fun m _ hm ↦ (toCantor_eq_true_iff X m).mpr hm)
  rw [hcount]
  have hinf : (Set.ofPred (· ∈ X)).Infinite := X.infinite
  exact ⟨fun h ↦ h ▸ ⟨X.enum_mem i, Nat.count_nth_of_infinite (p := (· ∈ X)) hinf i⟩,
    fun ⟨hk, hi⟩ ↦ hi ▸ Nat.nth_count (p := (· ∈ X)) hk⟩

lemma isClopen_setOf_enum_eq (i k : ℕ) : IsClopen {X : InfSubNat | X.enum i = k} := by
  have h : {X : InfSubNat | X.enum i = k} = {X : InfSubNat | k ∈ X} ∩
      ((fun X : InfSubNat ↦ Nat.count (fun m ↦ X.toCantor m = true) k) ⁻¹' {i}) :=
    Set.ext fun X ↦ enum_eq_iff_mem_and_count_eq X i k
  exact h ▸ (isClopen_setOf_mem k).inter
    ((isClopen_discrete {i}).preimage (continuous_count_toCantor k))

/-- Evaluation `X ↦ X.enum i` is continuous into discrete `ℕ`. -/
@[continuity, fun_prop]
theorem continuous_enum (i : ℕ) : Continuous (fun X : InfSubNat ↦ X.enum i) :=
  continuous_discrete_rng.mpr fun k ↦ (isClopen_setOf_enum_eq i k).isOpen

@[fun_prop] theorem measurable_enum (i : ℕ) : Measurable (fun X : InfSubNat ↦ X.enum i) :=
  (continuous_enum i).measurable

/-- Minimum evaluation `X ↦ X.min` is continuous into discrete `ℕ`. -/
@[continuity, fun_prop]
theorem continuous_min : Continuous (fun X : InfSubNat ↦ X.min) := continuous_enum 0

@[fun_prop]
theorem measurable_min : Measurable (fun X : InfSubNat ↦ X.min) := continuous_min.measurable

end InfSubNat

/-- `s : Finset ℕ` is an **initial segment** of `t : Set ℕ` (`s ⊑ t`) if `(s : Set ℕ) = t` or
there exists `k ∈ t` with `(s : Set ℕ) = {n ∈ t | n < k}`. -/
def IsNatInitialSegment (s : Finset ℕ) (t : Set ℕ) : Prop :=
  (s : Set ℕ) = t ∨ ∃ k ∈ t, (s : Set ℕ) = {n : ℕ | n ∈ t ∧ n < k}

lemma isNatInitialSegment_def (s : Finset ℕ) (t : Set ℕ) :
    IsNatInitialSegment s t =
      ((s : Set ℕ) = t ∨ ∃ k ∈ t, (s : Set ℕ) = {n : ℕ | n ∈ t ∧ n < k}) := rfl

@[simp, grind =] lemma isNatInitialSegment_iff {s : Finset ℕ} {t : Set ℕ} :
    IsNatInitialSegment s t ↔ ↑s = t ∨ ∃ k ∈ t, ↑s = {n : ℕ | n ∈ t ∧ n < k} := Iff.rfl

@[grind .] lemma isNatInitialSegment_empty (t : Set ℕ) : IsNatInitialSegment ∅ t := by
  rcases t.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl Finset.coe_empty
  · refine Or.inr ⟨sInf t, Nat.sInf_mem hne, Set.ext fun n ↦ ?_⟩
    simpa using Nat.sInf_le

@[grind .]
lemma isNatInitialSegment_coe_self (s : Finset ℕ) : IsNatInitialSegment s ↑s := Or.inl rfl

lemma IsNatInitialSegment.subset {s : Finset ℕ} {t : Set ℕ} (h : IsNatInitialSegment s t) :
    ↑s ⊆ t := h.elim Eq.subset fun ⟨_, _, hk⟩ _ hn ↦ (hk ▸ hn).1

lemma IsNatInitialSegment.mem_of_lt {s : Finset ℕ} {t : Set ℕ} (h : IsNatInitialSegment s t)
    {n m : ℕ} (hn : n ∈ s) (hm : m ∈ t) (hmn : m < n) : m ∈ s := by
  rw [← Finset.mem_coe] at hn ⊢
  rcases h with h | ⟨_, _, h⟩
  · rwa [h]
  · rw [h] at hn ⊢
    exact ⟨hm, hmn.trans hn.2⟩

lemma IsNatInitialSegment.lt_of_notMem {s : Finset ℕ} {t : Set ℕ} (h : IsNatInitialSegment s t)
    {a n : ℕ} (ha : a ∈ s) (hn : n ∈ t) (hns : n ∉ s) : a < n :=
  lt_of_not_ge fun hle ↦ hns (hle.eq_or_lt.elim (· ▸ ha) (h.mem_of_lt ha hn))

lemma IsNatInitialSegment.trans {s t : Finset ℕ} {u : Set ℕ}
    (hst : IsNatInitialSegment s ↑t) (htu : IsNatInitialSegment t u) :
    IsNatInitialSegment s u := by
  rcases hst with hEq | ⟨k, hkt, hs⟩
  · exact Finset.coe_injective hEq ▸ htu
  · refine Or.inr ⟨k, htu.subset hkt, ?_⟩
    rw [hs]
    exact Set.ext fun n ↦ ⟨fun ⟨hnt, hnk⟩ ↦ ⟨htu.subset hnt, hnk⟩,
      fun ⟨hnu, hnk⟩ ↦ ⟨htu.mem_of_lt hkt hnu hnk, hnk⟩⟩

lemma exists_isNatInitialSegment :
    ∃ (s : Finset ℕ) (t : Set ℕ), s.Nonempty ∧ IsNatInitialSegment s t :=
  ⟨{0}, Set.univ, Finset.singleton_nonempty 0, Or.inr ⟨1, trivial, by ext n; simp⟩⟩

lemma not_isNatInitialSegment_singleton_one_univ :
    ¬ IsNatInitialSegment ({1} : Finset ℕ) Set.univ := fun h ↦ by
  simpa using h.mem_of_lt (Finset.mem_singleton_self 1) trivial Nat.zero_lt_one

lemma isNatInitialSegment_coe_iff_exists {s : Finset ℕ} {X : InfSubNat} :
    IsNatInitialSegment s ↑X ↔ ∃ k ∈ X, (↑s : Set ℕ) = {n : ℕ | n ∈ X ∧ n < k} :=
  ⟨fun h ↦ h.resolve_left fun hEq ↦ X.infinite (hEq ▸ s.finite_toSet), Or.inr⟩

/-- `s : Finset ℕ` is an initial segment of `X : InfSubNat` iff `(s : Set ℕ)` is the image of
`Set.Iio s.card` under `X.enum`. -/
theorem isNatInitialSegment_coe_iff_eq_image_enum_Iio {s : Finset ℕ} {X : InfSubNat} :
    IsNatInitialSegment s ↑X ↔ (↑s : Set ℕ) = X.enum '' Set.Iio s.card := by
  rw [isNatInitialSegment_coe_iff_exists]
  refine ⟨?_, fun hs ↦ ⟨X.enum s.card, X.enum_mem _,
    hs.trans (X.setOf_mem_and_lt_enum_eq_image_Iio s.card).symm⟩⟩
  rintro ⟨k, hkX, hs⟩
  obtain ⟨m, rfl⟩ := X.mem_iff_exists_enum_eq.mp hkX
  rw [X.setOf_mem_and_lt_enum_eq_image_Iio m] at hs
  have hfin : s = (Finset.range m).map ⟨X.enum, X.enum_injective⟩ :=
    Finset.coe_injective (by simpa [Finset.coe_map] using hs)
  have hcard : s.card = m := by simp [hfin]
  rwa [hcard]

lemma isNatInitialSegment_coe_iff_eq_setOf_lt_enum_card {s : Finset ℕ} {X : InfSubNat} :
    IsNatInitialSegment s ↑X ↔ (↑s : Set ℕ) = {n : ℕ | n ∈ X ∧ n < X.enum s.card} := by
  rw [isNatInitialSegment_coe_iff_eq_image_enum_Iio, X.setOf_mem_and_lt_enum_eq_image_Iio]

/-- The finite prefix of the first `m` elements of `X : InfSubNat`. -/
noncomputable def InfSubNat.initialFinset (X : InfSubNat) (m : ℕ) : Finset ℕ :=
  (Finset.range m).map ⟨X.enum, X.enum_injective⟩

lemma InfSubNat.initialFinset_def (X : InfSubNat) (m : ℕ) :
    X.initialFinset m = (Finset.range m).map ⟨X.enum, X.enum_injective⟩ := rfl

@[simp, grind =]
lemma InfSubNat.card_initialFinset (X : InfSubNat) (m : ℕ) : (X.initialFinset m).card = m := by
  simp [InfSubNat.initialFinset]

@[simp, grind =] lemma InfSubNat.coe_initialFinset (X : InfSubNat) (m : ℕ) :
    (X.initialFinset m : Set ℕ) = X.enum '' Set.Iio m := by
  ext n; simp [InfSubNat.initialFinset]

@[simp, grind =] lemma InfSubNat.mem_initialFinset {X : InfSubNat} {m n : ℕ} :
    n ∈ X.initialFinset m ↔ n ∈ X ∧ n < X.enum m := by
  rw [← Finset.mem_coe, X.coe_initialFinset, ← X.setOf_mem_and_lt_enum_eq_image_Iio]; rfl

lemma InfSubNat.isNatInitialSegment_initialFinset (X : InfSubNat) (m : ℕ) :
    IsNatInitialSegment (X.initialFinset m) ↑X := by
  rw [isNatInitialSegment_coe_iff_eq_image_enum_Iio, X.card_initialFinset, X.coe_initialFinset]

/-- The basic cylinder `[s] = {X : InfSubNat | IsNatInitialSegment s X}`. -/
def infSubCylinder (s : Finset ℕ) : Set InfSubNat := {X : InfSubNat | IsNatInitialSegment s ↑X}

lemma infSubCylinder_def (s : Finset ℕ) :
    infSubCylinder s = {X : InfSubNat | IsNatInitialSegment s ↑X} := rfl

@[simp, grind =] lemma mem_infSubCylinder_iff {s : Finset ℕ} {X : InfSubNat} :
    X ∈ infSubCylinder s ↔ IsNatInitialSegment s ↑X := Iff.rfl

@[simp, grind =] lemma infSubCylinder_empty : infSubCylinder ∅ = Set.univ :=
  Set.eq_univ_of_forall fun X ↦ isNatInitialSegment_empty ↑X

lemma mem_infSubCylinder_iff_forall {s : Finset ℕ} {X : InfSubNat} :
    X ∈ infSubCylinder s ↔
      (∀ n ∈ s, n ∈ X ∧ n < X.enum s.card) ∧ ∀ i ∈ Finset.range s.card, X.enum i ∈ s := by
  rw [mem_infSubCylinder_iff, isNatInitialSegment_coe_iff_eq_setOf_lt_enum_card, Set.ext_iff]
  refine ⟨fun hs ↦ ⟨fun n hn ↦ (hs n).mp hn, fun i hi ↦ (hs _).mpr
    ⟨X.enum_mem i, X.enum_lt_enum.mpr (Finset.mem_range.mp hi)⟩⟩, fun ⟨h1, h2⟩ n ↦
    ⟨fun hn ↦ h1 n hn, fun ⟨hnX, hlt⟩ ↦ ?_⟩⟩
  obtain ⟨i, rfl⟩ := X.mem_iff_exists_enum_eq.mp hnX
  exact h2 i (Finset.mem_range.mpr (X.enum_lt_enum.mp hlt))

/-- Every basic cylinder `infSubCylinder s` is clopen in `InfSubNat`. -/
theorem isClopen_infSubCylinder (s : Finset ℕ) : IsClopen (infSubCylinder s) := by
  have h : infSubCylinder s =
      (⋂ n ∈ s, ({X : InfSubNat | n ∈ X} ∩
        ((fun X : InfSubNat ↦ X.enum s.card) ⁻¹' Set.Ioi n))) ∩
      (⋂ i ∈ Finset.range s.card, (fun X : InfSubNat ↦ X.enum i) ⁻¹' (s : Set ℕ)) := by
    ext X
    rw [mem_infSubCylinder_iff_forall]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_Ioi, Finset.mem_coe]
  rw [h]
  refine (s.finite_toSet.isClopen_biInter fun n _ ↦ ?_).inter
    ((Finset.range s.card).finite_toSet.isClopen_biInter fun i _ ↦ ?_)
  · exact (InfSubNat.isClopen_setOf_mem n).inter
      ((isClopen_discrete (Set.Ioi n)).preimage (InfSubNat.continuous_enum s.card))
  · exact (isClopen_discrete (s : Set ℕ)).preimage (InfSubNat.continuous_enum i)

/-- Every basic cylinder `infSubCylinder s` is open in `InfSubNat`. -/
theorem isOpen_infSubCylinder (s : Finset ℕ) : IsOpen (infSubCylinder s) :=
  (isClopen_infSubCylinder s).isOpen

/-- Every basic cylinder `infSubCylinder s` is closed in `InfSubNat`. -/
theorem isClosed_infSubCylinder (s : Finset ℕ) : IsClosed (infSubCylinder s) :=
  (isClopen_infSubCylinder s).isClosed

@[measurability]
theorem measurableSet_infSubCylinder (s : Finset ℕ) : MeasurableSet (infSubCylinder s) :=
  (isOpen_infSubCylinder s).measurableSet

/-- Every open neighborhood of `X` in `InfSubNat` contains `infSubCylinder (X.initialFinset m)` for
some `m ≥ k`. -/
lemma _root_.IsOpen.exists_initialFinset_infSubCylinder_subset {U : Set InfSubNat} (hU : IsOpen U)
    {X : InfSubNat} (hXU : X ∈ U) (k : ℕ) :
    ∃ m : ℕ, k ≤ m ∧ infSubCylinder (X.initialFinset m) ⊆ U := by
  obtain ⟨V, hV, rfl⟩ := InfSubNat.isInducing_toCantor.isOpen_iff.mp hU
  obtain ⟨I, u, hu, hIsub⟩ := isOpen_pi_iff.mp hV X.toCantor hXU
  let m : ℕ := max k (I.sup id + 1)
  refine ⟨m, le_max_left k (I.sup id + 1), fun Y hY ↦ hIsub fun n hnI ↦ ?_⟩
  have hn_lt_m : n < m :=
    (Nat.lt_succ_of_le (Finset.le_sup (f := id) hnI)).trans_le (le_max_right k (I.sup id + 1))
  have hnX : n < X.enum m := hn_lt_m.trans_le (X.le_enum m)
  have hnY : n < Y.enum m := hn_lt_m.trans_le (Y.le_enum m)
  have hYs : IsNatInitialSegment (X.initialFinset m) ↑Y := hY
  rw [isNatInitialSegment_coe_iff_eq_setOf_lt_enum_card, X.card_initialFinset] at hYs
  have hYn : (n ∈ Y) ↔ (n ∈ X) := by
    simpa only [Set.mem_ofPred_eq, Finset.mem_coe, InfSubNat.mem_initialFinset, hnY, hnX,
      and_true] using Set.ext_iff.mp hYs.symm n
  have hCantor : Y.toCantor n = X.toCantor n :=
    Bool.eq_iff_iff.mpr ((Y.toCantor_eq_true_iff n).trans
      (hYn.trans (X.toCantor_eq_true_iff n).symm))
  exact hCantor ▸ (hu n hnI).2

/-- The countable family `Set.range infSubCylinder` forms a topological basis of `InfSubNat`. -/
theorem isTopologicalBasis_range_infSubCylinder :
    IsTopologicalBasis (Set.range infSubCylinder) := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ ⟨s, hs⟩ ↦ hs ▸ isOpen_infSubCylinder s) ?_
  intro X U hXU hU
  obtain ⟨m, -, hm⟩ := hU.exists_initialFinset_infSubCylinder_subset hXU 0
  exact ⟨infSubCylinder (X.initialFinset m), ⟨X.initialFinset m, rfl⟩,
    X.isNatInitialSegment_initialFinset m, hm⟩

/-- The Borel `σ`-algebra on `InfSubNat` is generated by `Set.range infSubCylinder`. -/
theorem borel_infSubNat_eq_generateFrom_range_infSubCylinder :
    InfSubNat.instMeasurableSpace = MeasurableSpace.generateFrom (Set.range infSubCylinder) :=
  borel_eq_generateFrom_of_subbasis isTopologicalBasis_range_infSubCylinder.eq_generateFrom

end EnumerationAndInitialSegments

section ShiftMapAndRamseyCubes

/-- The shift map `shiftMap X = X \ {X.min}` on `InfSubNat`. -/
noncomputable def shiftMap (X : InfSubNat) : InfSubNat :=
  ⟨(X : Set ℕ) \ {X.min}, X.infinite.sdiff (Set.finite_singleton X.min)⟩

lemma shiftMap_def (X : InfSubNat) :
    shiftMap X = ⟨(X : Set ℕ) \ {X.min}, X.infinite.sdiff (Set.finite_singleton X.min)⟩ := rfl

@[simp, grind =]
theorem coe_shiftMap (X : InfSubNat) : (shiftMap X : Set ℕ) = (↑X : Set ℕ) \ {X.min} := rfl

@[simp, grind =]
lemma mem_shiftMap_iff {X : InfSubNat} {n : ℕ} : n ∈ shiftMap X ↔ n ∈ X ∧ n ≠ X.min := Iff.rfl

lemma mem_shiftMap_iff_gt_min {X : InfSubNat} {n : ℕ} : n ∈ shiftMap X ↔ n ∈ X ∧ X.min < n :=
  mem_shiftMap_iff.trans <| and_congr_right fun hn ↦
    ⟨fun hne ↦ lt_of_le_of_ne (X.min_le hn) hne.symm, ne_of_gt⟩

lemma shiftMap_subset (X : InfSubNat) : (shiftMap X : Set ℕ) ⊆ ↑X := Set.sdiff_subset

lemma iterate_shiftMap_subset (X : InfSubNat) (n : ℕ) : ((shiftMap^[n]) X : Set ℕ) ⊆ ↑X := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih => exact Function.iterate_succ_apply' shiftMap n X ▸ (shiftMap_subset _).trans ih

lemma shiftMap_eq_ofStrictMono (X : InfSubNat) :
    shiftMap X = InfSubNat.ofStrictMono (fun i ↦ X.enum (i + 1))
      (X.strictMono_enum.comp (strictMono_id.add_const 1)) := by
  refine SetLike.ext fun n ↦ ?_
  rw [mem_shiftMap_iff, InfSubNat.mem_ofStrictMono, Set.mem_range, X.mem_iff_exists_enum_eq,
    InfSubNat.min_eq_enum_zero]
  refine ⟨?_, fun ⟨i, hi⟩ ↦ ⟨⟨i + 1, hi⟩, hi ▸ (X.enum_lt_enum.mpr (Nat.succ_pos i)).ne'⟩⟩
  rintro ⟨⟨_ | i, hi⟩, hne⟩
  · exact False.elim (hne hi.symm)
  · exact ⟨i, hi⟩

@[simp, grind =]
theorem enum_shiftMap (X : InfSubNat) (i : ℕ) : (shiftMap X).enum i = X.enum (i + 1) := by
  rw [shiftMap_eq_ofStrictMono, InfSubNat.enum_ofStrictMono]

@[simp, grind =] theorem enum_iterate_shiftMap (X : InfSubNat) (n i : ℕ) :
    ((shiftMap^[n]) X).enum i = X.enum (n + i) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', enum_shiftMap, ih (i + 1), Nat.add_right_comm, Nat.add_assoc]

@[simp, grind =]
lemma min_shiftMap (X : InfSubNat) : (shiftMap X).min = X.enum 1 := enum_shiftMap X 0

@[simp, grind =]
lemma min_iterate_shiftMap (X : InfSubNat) (n : ℕ) : ((shiftMap^[n]) X).min = X.enum n := by
  rw [InfSubNat.min_eq_enum_zero, enum_iterate_shiftMap, Nat.add_zero]

lemma min_lt_min_shiftMap (X : InfSubNat) : X.min < (shiftMap X).min := by
  rw [InfSubNat.min_eq_enum_zero, min_shiftMap, X.enum_lt_enum]
  exact Nat.zero_lt_one

/-- `shiftMap` has no fixed points (`shiftMap X ≠ X`). -/
theorem shiftMap_ne_self (X : InfSubNat) : shiftMap X ≠ X := fun h ↦
  (min_lt_min_shiftMap X).ne (congrArg InfSubNat.min h).symm

@[simp, grind =] theorem iterate_shiftMap_eq_iff (X : InfSubNat) {m n : ℕ} :
    (shiftMap^[m]) X = (shiftMap^[n]) X ↔ m = n :=
  ⟨fun h ↦ X.enum_eq_enum.mp (by simpa using congrArg InfSubNat.min h), fun h ↦ h ▸ rfl⟩

lemma toCantor_shiftMap (X : InfSubNat) (n : ℕ) :
    (shiftMap X).toCantor n = (X.toCantor n && decide (n ≠ X.min)) := Bool.eq_iff_iff.mpr (by simp)

/-- `shiftMap` is continuous on `InfSubNat`. -/
@[continuity, fun_prop] theorem continuous_shiftMap : Continuous shiftMap := by
  rw [InfSubNat.continuous_iff_forall_continuous_toCantor]
  intro n
  simp only [toCantor_shiftMap]
  exact (continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ p.1 && p.2)).comp
    ((InfSubNat.continuous_toCantor_apply n).prodMk
      ((continuous_of_discreteTopology (f := fun m : ℕ ↦ decide (n ≠ m))).comp
        InfSubNat.continuous_min))

@[fun_prop] theorem measurable_shiftMap : Measurable shiftMap := continuous_shiftMap.measurable

lemma coe_eq_insert_min_of_shiftMap_eq {X Y : InfSubNat} (h : shiftMap X = Y) :
    (↑X : Set ℕ) = insert X.min ↑Y := by
  subst h
  exact (Set.insert_sdiff_self_of_mem X.min_mem).symm

lemma min_lt_min_of_shiftMap_eq {X Y : InfSubNat} (h : shiftMap X = Y) : X.min < Y.min :=
  h ▸ min_lt_min_shiftMap X

/-- `shiftMap` is finite-to-`1`: every singleton fiber `shiftMap ⁻¹' {Y}` is finite. -/
theorem finite_preimage_shiftMap_singleton (Y : InfSubNat) : (shiftMap ⁻¹' {Y}).Finite := by
  let f : (shiftMap ⁻¹' {Y}) → Fin Y.min :=
      fun X ↦ ⟨X.val.min, min_lt_min_of_shiftMap_eq X.property⟩
  have hInj : Function.Injective f := fun X₁ X₂ hEq ↦ Subtype.ext <| SetLike.ext' <| by
    have hmin : X₁.val.min = X₂.val.min := congrArg Fin.val hEq
    rw [coe_eq_insert_min_of_shiftMap_eq X₁.property, coe_eq_insert_min_of_shiftMap_eq
        X₂.property, hmin]
  have : Finite (shiftMap ⁻¹' {Y}) := Finite.of_injective f hInj
  exact Set.toFinite _

/-- A subset `F ⊆ InfSubNat` is **shift-invariant** if `shiftMap X ∈ F` whenever `X ∈ F`. -/
def InfSubNat.IsShiftInvariant (F : Set InfSubNat) : Prop :=
  ∀ ⦃X : InfSubNat⦄, X ∈ F → shiftMap X ∈ F

lemma InfSubNat.isShiftInvariant_def (F : Set InfSubNat) :
    InfSubNat.IsShiftInvariant F = ∀ ⦃X : InfSubNat⦄, X ∈ F → shiftMap X ∈ F := rfl

@[simp, grind =] lemma InfSubNat.isShiftInvariant_iff {F : Set InfSubNat} :
    InfSubNat.IsShiftInvariant F ↔ ∀ ⦃X : InfSubNat⦄, X ∈ F → shiftMap X ∈ F := Iff.rfl

lemma InfSubNat.isShiftInvariant_univ : InfSubNat.IsShiftInvariant Set.univ := fun _ _ ↦ trivial

lemma InfSubNat.isShiftInvariant_empty : InfSubNat.IsShiftInvariant ∅ := fun _ h ↦ h

lemma InfSubNat.IsShiftInvariant.iterate_mem {F : Set InfSubNat}
    (hF : InfSubNat.IsShiftInvariant F) {X : InfSubNat} (hX : X ∈ F) (n : ℕ) :
    (shiftMap^[n]) X ∈ F := by
  induction n with
  | zero => exact hX
  | succ n ih => exact Function.iterate_succ_apply' shiftMap n X ▸ hF ih

lemma InfSubNat.exists_nonempty_isShiftInvariant :
    ∃ F : Set InfSubNat, F.Nonempty ∧ InfSubNat.IsShiftInvariant F :=
  ⟨Set.univ, Set.univ_nonempty, InfSubNat.isShiftInvariant_univ⟩

lemma InfSubNat.not_isShiftInvariant_singleton (X : InfSubNat) :
    ¬ InfSubNat.IsShiftInvariant ({X} : Set InfSubNat) := fun h ↦
  shiftMap_ne_self X (Set.mem_singleton_iff.mp (h (Set.mem_singleton X)))

/-- Restriction of `shiftMap` to a shift-invariant subset `F : Set InfSubNat`. -/
noncomputable def shiftMapRestrict {F : Set InfSubNat} (hF : InfSubNat.IsShiftInvariant F)
    (X : F) : F := ⟨shiftMap X.val, hF X.property⟩

lemma shiftMapRestrict_def {F : Set InfSubNat} (hF : InfSubNat.IsShiftInvariant F) (X : F) :
    shiftMapRestrict hF X = ⟨shiftMap X.val, hF X.property⟩ := rfl

@[simp, grind =]
lemma coe_shiftMapRestrict {F : Set InfSubNat} (hF : InfSubNat.IsShiftInvariant F) (X : F) :
    (shiftMapRestrict hF X : InfSubNat) = shiftMap X.val := rfl

@[simp, grind =]
lemma coe_iterate_shiftMapRestrict {F : Set InfSubNat} (hF : InfSubNat.IsShiftInvariant F)
    (X : F) (n : ℕ) :
    (((shiftMapRestrict hF)^[n] X : F) : InfSubNat) = (shiftMap^[n]) X.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_shiftMapRestrict, ih]

@[continuity, fun_prop]
theorem continuous_shiftMapRestrict {F : Set InfSubNat} (hF : InfSubNat.IsShiftInvariant F) :
    Continuous (shiftMapRestrict hF) :=
  (continuous_shiftMap.comp continuous_subtypeVal).subtype_mk fun X ↦ hF X.property

@[fun_prop]
theorem measurable_shiftMapRestrict {F : Set InfSubNat} (hF : InfSubNat.IsShiftInvariant F) :
    Measurable (shiftMapRestrict hF) := (continuous_shiftMapRestrict hF).measurable

/-- On any shift-invariant subset `F`, `shiftMapRestrict hF` is finite-to-`1`. -/
theorem finite_preimage_shiftMapRestrict_singleton {F : Set InfSubNat}
    (hF : InfSubNat.IsShiftInvariant F) (Y : F) :
    (shiftMapRestrict hF ⁻¹' {Y}).Finite :=
  ((finite_preimage_shiftMap_singleton Y.val).preimage Subtype.val_injective.injOn).subset
    fun _ hX ↦ congrArg Subtype.val hX

/-- Shift-tail equivalence setoid relating `X, Y : InfSubNat` when
`(shiftMap^[m]) X = (shiftMap^[n]) Y`. -/
def shiftTailSetoid : Setoid InfSubNat where
  r X Y := ∃ m n : ℕ, (shiftMap^[m]) X = (shiftMap^[n]) Y
  iseqv :=
    { refl := fun _ ↦ ⟨0, 0, rfl⟩
      symm := fun ⟨m, n, h⟩ ↦ ⟨n, m, h.symm⟩
      trans := by
        rintro _ _ _ ⟨m₁, n₁, h₁⟩ ⟨m₂, n₂, h₂⟩
        refine ⟨m₂ + m₁, n₁ + n₂, ?_⟩
        rw [Function.iterate_add_apply, h₁, ← Function.iterate_add_apply, Nat.add_comm m₂ n₁,
          Function.iterate_add_apply, h₂, ← Function.iterate_add_apply] }

/-- Selected representative of the `shiftTailSetoid` equivalence class of `X : InfSubNat`. -/
noncomputable def shiftTailRep (X : InfSubNat) : InfSubNat :=
  Quotient.out (Quotient.mk shiftTailSetoid X)

lemma exists_iterate_eq_shiftTailRep (X : InfSubNat) :
    ∃ p : ℕ × ℕ, (shiftMap^[p.1]) X = (shiftMap^[p.2]) (shiftTailRep X) :=
  let ⟨m, n, h⟩ := shiftTailSetoid.symm
    (Quotient.exact (Quotient.out_eq (Quotient.mk shiftTailSetoid X)))
  ⟨(m, n), h⟩

/-- Classical `2`-coloring `InfSubNat → Bool` flipping parity along `shiftMap`. -/
noncomputable def shiftTailParityColor (X : InfSubNat) : Bool :=
  let p := Classical.choose (exists_iterate_eq_shiftTailRep X)
  decide ((p.1 + p.2) % 2 = 1)

/-- `shiftMap` flips the Boolean parity of `shiftTailParityColor`. -/
@[simp, grind =] theorem shiftTailParityColor_shiftMap (X : InfSubNat) :
    shiftTailParityColor (shiftMap X) = !shiftTailParityColor X := by
  let pX := Classical.choose (exists_iterate_eq_shiftTailRep X)
  let pSX := Classical.choose (exists_iterate_eq_shiftTailRep (shiftMap X))
  have hpX := Classical.choose_spec (exists_iterate_eq_shiftTailRep X)
  have hpSX := Classical.choose_spec (exists_iterate_eq_shiftTailRep (shiftMap X))
  have hrep : shiftTailRep (shiftMap X) = shiftTailRep X :=
    congrArg Quotient.out (Quotient.sound ⟨0, 1, rfl⟩)
  have hiter : (shiftMap^[pX.1 + pSX.2]) (shiftTailRep X) =
      (shiftMap^[pSX.1 + 1 + pX.2]) (shiftTailRep X) := by
    calc (shiftMap^[pX.1 + pSX.2]) (shiftTailRep X)
      _ = (shiftMap^[pX.1]) ((shiftMap^[pSX.2]) (shiftTailRep (shiftMap X))) := by
          rw [Function.iterate_add_apply, hrep]
      _ = (shiftMap^[pX.1]) ((shiftMap^[pSX.1 + 1]) X) := by
          rw [← hpSX, Function.iterate_succ_apply]
      _ = (shiftMap^[pSX.1 + 1]) ((shiftMap^[pX.1]) X) := by
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      _ = (shiftMap^[pSX.1 + 1 + pX.2]) (shiftTailRep X) := by
          rw [hpX, ← Function.iterate_add_apply]
  have hnat : pX.1 + pSX.2 = pSX.1 + 1 + pX.2 :=
    (iterate_shiftMap_eq_iff (shiftTailRep X)).mp hiter
  simp only [shiftTailParityColor]
  by_cases h1 : (pX.1 + pX.2) % 2 = 1
  · simp [pX, pSX, h1, show (pSX.1 + pSX.2) % 2 ≠ 1 by omega]
  · simp [pX, pSX, h1, show (pSX.1 + pSX.2) % 2 = 1 by omega]

/-- `shiftTailParityColor` assigns distinct values to `shiftMap X` and `X`. -/
theorem shiftTailParityColor_shiftMap_ne (X : InfSubNat) :
    shiftTailParityColor (shiftMap X) ≠ shiftTailParityColor X := by
  rw [shiftTailParityColor_shiftMap]; exact Bool.not_ne_self _

/-- Relativized Ramsey cube `[Y]^∞ = {X : InfSubNat | (X : Set ℕ) ⊆ Y}`. -/
def infSubCube (Y : InfSubNat) : Set InfSubNat := {X : InfSubNat | (↑X : Set ℕ) ⊆ ↑Y}

lemma infSubCube_def (Y : InfSubNat) : infSubCube Y = {X : InfSubNat | (↑X : Set ℕ) ⊆ ↑Y} := rfl

@[simp, grind =]
lemma mem_infSubCube_iff {Y X : InfSubNat} : X ∈ infSubCube Y ↔ (↑X : Set ℕ) ⊆ ↑Y := Iff.rfl

lemma self_mem_infSubCube (Y : InfSubNat) : Y ∈ infSubCube Y := Set.Subset.rfl

@[simp, grind =]
lemma infSubCube_univ : infSubCube InfSubNat.univ = Set.univ := by ext X; simp [infSubCube]

lemma infSubCube_mono {Y Z : InfSubNat} (h : (↑Z : Set ℕ) ⊆ ↑Y) :
    infSubCube Z ⊆ infSubCube Y := fun _ hX ↦ hX.trans h

lemma InfSubNat.isShiftInvariant_infSubCube (Y : InfSubNat) :
    InfSubNat.IsShiftInvariant (infSubCube Y) := fun _ hX ↦ (shiftMap_subset _).trans hX

/-- Every relativized Ramsey cube `infSubCube Y` is closed in `InfSubNat`. -/
theorem isClosed_infSubCube (Y : InfSubNat) : IsClosed (infSubCube Y) := by
  have h : infSubCube Y = ⋂ n ∈ (Y : Set ℕ)ᶜ, {X : InfSubNat | n ∉ X} := by
    ext X
    simp only [mem_infSubCube_iff, Set.subset_def, Set.mem_iInter, Set.mem_compl_iff,
      SetLike.mem_coe, Set.mem_ofPred_eq]
    exact ⟨fun h n hnY hnX ↦ hnY (h n hnX), fun h n hnX ↦ by_contra fun hnY ↦ h n hnY hnX⟩
  rw [h]
  exact isClosed_biInter fun n _ ↦ (InfSubNat.isClopen_setOf_notMem n).isClosed

end ShiftMapAndRamseyCubes

section EllentuckTopologyAndClopenBasis

open Set TopologicalSpace

/-- Strict separation `s < Y` between `s : Finset ℕ` and `Y : InfSubNat`: `a < b` for all `a ∈ s`
and `b ∈ Y`. -/
def FinsetLtInfSub (s : Finset ℕ) (Y : InfSubNat) : Prop := ∀ a ∈ s, ∀ b ∈ Y, a < b

lemma finsetLtInfSub_def (s : Finset ℕ) (Y : InfSubNat) :
    FinsetLtInfSub s Y = ∀ a ∈ s, ∀ b ∈ Y, a < b := rfl

@[simp, grind =] lemma finsetLtInfSub_iff {s : Finset ℕ} {Y : InfSubNat} :
    FinsetLtInfSub s Y ↔ ∀ a ∈ s, ∀ b ∈ Y, a < b := Iff.rfl

@[grind .] lemma finsetLtInfSub_empty (Y : InfSubNat) : FinsetLtInfSub ∅ Y :=
  fun _ ha ↦ False.elim (Finset.notMem_empty _ ha)

lemma FinsetLtInfSub.mono_left {s₁ s₂ : Finset ℕ} {Y : InfSubNat}
    (h : FinsetLtInfSub s₂ Y) (hs : s₁ ⊆ s₂) : FinsetLtInfSub s₁ Y := fun a ha ↦ h a (hs ha)

lemma FinsetLtInfSub.mono_right {s : Finset ℕ} {Y Z : InfSubNat}
    (h : FinsetLtInfSub s Y) (hZ : (↑Z : Set ℕ) ⊆ ↑Y) : FinsetLtInfSub s Z :=
  fun a ha b hb ↦ h a ha b (hZ hb)

lemma FinsetLtInfSub.union_iff {s₁ s₂ : Finset ℕ} {Y : InfSubNat} :
    FinsetLtInfSub (s₁ ∪ s₂) Y ↔ FinsetLtInfSub s₁ Y ∧ FinsetLtInfSub s₂ Y := by
  simp only [FinsetLtInfSub, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun a ha ↦ h a (Or.inl ha), fun a ha ↦ h a (Or.inr ha)⟩,
    fun ⟨h₁, h₂⟩ a ha ↦ ha.elim (h₁ a) (h₂ a)⟩

lemma finsetLtInfSub_singleton_zero_Ici_one :
    FinsetLtInfSub ({0} : Finset ℕ) (InfSubNat.Ici 1) :=
  fun a ha _ hb ↦ by simp only [Finset.mem_singleton] at ha; subst ha; exact hb

lemma exists_finsetLtInfSub :
    ∃ (s : Finset ℕ) (Y : InfSubNat), s.Nonempty ∧ FinsetLtInfSub s Y :=
  ⟨{0}, InfSubNat.Ici 1, Finset.singleton_nonempty 0, finsetLtInfSub_singleton_zero_Ici_one⟩

lemma not_finsetLtInfSub_singleton_zero_univ :
    ¬ FinsetLtInfSub ({0} : Finset ℕ) InfSubNat.univ :=
  fun h ↦ (h 0 (Finset.mem_singleton_self 0) 0 trivial).false

namespace InfSubNat

lemma infinite_setOf_gt (Y : InfSubNat) (m : ℕ) : {n : ℕ | n ∈ Y ∧ m < n}.Infinite := by
  refine (Y.infinite.sdiff (Set.finite_Iic m)).mono ?_
  rintro _ ⟨h₁, h₂⟩
  exact ⟨h₁, not_le.mp h₂⟩

/-- Tail `Y / m = {n ∈ Y | m < n} : InfSubNat` strictly above `m : ℕ`. -/
def dropUpTo (Y : InfSubNat) (m : ℕ) : InfSubNat :=
  ⟨{n : ℕ | n ∈ Y ∧ m < n}, infinite_setOf_gt Y m⟩

lemma dropUpTo_def (Y : InfSubNat) (m : ℕ) :
    Y.dropUpTo m = ⟨{n : ℕ | n ∈ Y ∧ m < n}, infinite_setOf_gt Y m⟩ := rfl

@[simp, grind =] lemma coe_dropUpTo (Y : InfSubNat) (m : ℕ) :
    (Y.dropUpTo m : Set ℕ) = {n : ℕ | n ∈ Y ∧ m < n} := rfl

@[simp, grind =]
lemma mem_dropUpTo_iff {Y : InfSubNat} {m n : ℕ} : n ∈ Y.dropUpTo m ↔ n ∈ Y ∧ m < n := Iff.rfl

lemma dropUpTo_subset (Y : InfSubNat) (m : ℕ) : (Y.dropUpTo m : Set ℕ) ⊆ ↑Y := fun _ hn ↦ hn.1

lemma infinite_setOf_forall_gt (Y : InfSubNat) (s : Finset ℕ) :
    {n : ℕ | n ∈ Y ∧ ∀ a ∈ s, a < n}.Infinite := by
  refine (Y.dropUpTo (s.sup id)).infinite.mono ?_
  rintro _ ⟨h₁, h₂⟩
  exact ⟨h₁, fun a ha ↦ (Finset.le_sup (f := id) ha : a ≤ s.sup id).trans_lt h₂⟩

/-- Tail `Y / s = {n ∈ Y | ∀ a ∈ s, a < n} : InfSubNat` strictly above `s : Finset ℕ`. -/
def dropFinset (Y : InfSubNat) (s : Finset ℕ) : InfSubNat :=
  ⟨{n : ℕ | n ∈ Y ∧ ∀ a ∈ s, a < n}, infinite_setOf_forall_gt Y s⟩

lemma dropFinset_def (Y : InfSubNat) (s : Finset ℕ) :
    Y.dropFinset s = ⟨{n : ℕ | n ∈ Y ∧ ∀ a ∈ s, a < n}, infinite_setOf_forall_gt Y s⟩ := rfl

@[simp, grind =] lemma coe_dropFinset (Y : InfSubNat) (s : Finset ℕ) :
    (Y.dropFinset s : Set ℕ) = {n : ℕ | n ∈ Y ∧ ∀ a ∈ s, a < n} := rfl

@[simp, grind =] lemma mem_dropFinset_iff {Y : InfSubNat} {s : Finset ℕ} {n : ℕ} :
    n ∈ Y.dropFinset s ↔ n ∈ Y ∧ ∀ a ∈ s, a < n := Iff.rfl

lemma dropFinset_subset (Y : InfSubNat) (s : Finset ℕ) :
    (Y.dropFinset s : Set ℕ) ⊆ ↑Y := fun _ hn ↦ hn.1

@[simp, grind =] lemma dropFinset_empty (Y : InfSubNat) : Y.dropFinset ∅ = Y := by ext n; simp

lemma finsetLtInfSub_dropFinset (Y : InfSubNat) (s : Finset ℕ) :
    FinsetLtInfSub s (Y.dropFinset s) := fun a ha _ hb ↦ hb.2 a ha

lemma dropFinset_eq_self_of_finsetLtInfSub {Y : InfSubNat} {s : Finset ℕ}
    (h : FinsetLtInfSub s Y) : Y.dropFinset s = Y := by
  refine SetLike.ext fun n ↦ ?_
  simp only [mem_dropFinset_iff, and_iff_left_iff_imp]
  exact fun hn a ha ↦ h a ha n hn

lemma dropFinset_mono_left {Y Z : InfSubNat} (h : (↑Z : Set ℕ) ⊆ ↑Y) (s : Finset ℕ) :
    (Z.dropFinset s : Set ℕ) ⊆ (Y.dropFinset s : Set ℕ) := fun _ hn ↦ ⟨h hn.1, hn.2⟩

@[simp, grind =] lemma dropFinset_dropFinset (Y : InfSubNat) (s t : Finset ℕ) :
    (Y.dropFinset s).dropFinset t = Y.dropFinset (s ∪ t) := by
  refine SetLike.ext fun n ↦ ?_
  simp only [mem_dropFinset_iff, Finset.mem_union]
  exact ⟨fun ⟨⟨hnY, hs⟩, ht⟩ ↦ ⟨hnY, fun a ha ↦ ha.elim (hs a) (ht a)⟩,
    fun ⟨hnY, h⟩ ↦ ⟨⟨hnY, fun a ha ↦ h a (Or.inl ha)⟩, fun a ha ↦ h a (Or.inr ha)⟩⟩

lemma dropFinset_insert_eq_dropUpTo_of_finsetLtInfSub {Y : InfSubNat} {s : Finset ℕ} {m : ℕ}
    (hs : FinsetLtInfSub s Y) (hm : m ∈ Y) :
    Y.dropFinset (insert m s) = Y.dropUpTo m := by
  refine SetLike.ext fun n ↦ ?_
  simp only [mem_dropFinset_iff, Finset.mem_insert, forall_eq_or_imp, mem_dropUpTo_iff]
  exact ⟨fun ⟨hn, hmn, _⟩ ↦ ⟨hn, hmn⟩,
    fun ⟨hn, hmn⟩ ↦ ⟨hn, hmn, fun a ha ↦ (hs a ha m hm).trans hmn⟩⟩

/-- Appending `Y : InfSubNat` to `s : Finset ℕ` yields `s ∪ Y : InfSubNat`. -/
def appendFinset (s : Finset ℕ) (Y : InfSubNat) : InfSubNat :=
  ⟨(s : Set ℕ) ∪ ↑Y, Y.infinite.mono Set.subset_union_right⟩

lemma appendFinset_def (s : Finset ℕ) (Y : InfSubNat) :
    appendFinset s Y = ⟨(s : Set ℕ) ∪ ↑Y, Y.infinite.mono Set.subset_union_right⟩ := rfl

@[simp, grind =] lemma coe_appendFinset (s : Finset ℕ) (Y : InfSubNat) :
    (appendFinset s Y : Set ℕ) = (s : Set ℕ) ∪ ↑Y := rfl

@[simp, grind =] lemma mem_appendFinset_iff {s : Finset ℕ} {Y : InfSubNat} {n : ℕ} :
    n ∈ appendFinset s Y ↔ n ∈ s ∨ n ∈ Y := Set.mem_union _ _ _

lemma isNatInitialSegment_appendFinset {s : Finset ℕ} {Y : InfSubNat}
    (h : FinsetLtInfSub s Y) : IsNatInitialSegment s (appendFinset s Y : Set ℕ) :=
  Or.inr ⟨Y.min, Or.inr Y.min_mem, Set.ext fun n ↦
    ⟨fun hn ↦ ⟨Or.inl hn, h n hn Y.min Y.min_mem⟩,
      fun ⟨hn, hlt⟩ ↦ hn.elim id fun hnY ↦ False.elim (hlt.not_ge (Y.min_le hnY))⟩⟩

end InfSubNat

/-- Mathias/Ellentuck basic set `[s, Y] = {X : InfSubNat | s ⊑ X ∧ (X \ s) ⊆ Y}`. -/
def ellentuckSet (s : Finset ℕ) (Y : InfSubNat) : Set InfSubNat :=
  {X : InfSubNat | IsNatInitialSegment s ↑X ∧ ((↑X : Set ℕ) \ ↑s) ⊆ ↑Y}

lemma ellentuckSet_def (s : Finset ℕ) (Y : InfSubNat) :
    ellentuckSet s Y =
      {X : InfSubNat | IsNatInitialSegment s ↑X ∧ ((↑X : Set ℕ) \ ↑s) ⊆ ↑Y} := rfl

@[simp, grind =] lemma mem_ellentuckSet_iff {s : Finset ℕ} {Y X : InfSubNat} :
    X ∈ ellentuckSet s Y ↔ IsNatInitialSegment s ↑X ∧ ((↑X : Set ℕ) \ ↑s) ⊆ ↑Y := Iff.rfl

@[simp, grind =] lemma ellentuckSet_empty (Y : InfSubNat) : ellentuckSet ∅ Y = infSubCube Y := by
  ext X
  simp only [mem_ellentuckSet_iff, isNatInitialSegment_empty, Finset.coe_empty, Set.sdiff_empty,
    true_and, mem_infSubCube_iff]

@[simp, grind =]
lemma ellentuckSet_univ (s : Finset ℕ) : ellentuckSet s InfSubNat.univ = infSubCylinder s := by
  ext X; simp [mem_ellentuckSet_iff, mem_infSubCylinder_iff]

lemma ellentuckSet_subset_infSubCylinder (s : Finset ℕ) (Y : InfSubNat) :
    ellentuckSet s Y ⊆ infSubCylinder s := fun _ hX ↦ hX.1

lemma ellentuckSet_mono_right (s : Finset ℕ) {Y Z : InfSubNat} (h : (↑Z : Set ℕ) ⊆ ↑Y) :
    ellentuckSet s Z ⊆ ellentuckSet s Y := fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.trans h⟩

lemma ellentuckSet_eq_inter_infSubCylinder_infSubCube (s : Finset ℕ) (Y : InfSubNat) :
    ellentuckSet s Y = infSubCylinder s ∩ infSubCube (InfSubNat.appendFinset s Y) := by
  ext X
  simp only [mem_ellentuckSet_iff, mem_inter_iff, mem_infSubCylinder_iff, mem_infSubCube_iff,
    InfSubNat.coe_appendFinset]
  exact and_congr_right fun _ ↦ ⟨fun h n hnX ↦ (em (n ∈ (s : Set ℕ))).imp_right fun hns ↦
    h ⟨hnX, hns⟩, fun h _ ⟨hnX, hns⟩ ↦ (h hnX).resolve_left hns⟩

/-- Every Ellentuck basic set `ellentuckSet s Y` is closed in the Polish topology on `InfSubNat`. -/
theorem isClosed_ellentuckSet (s : Finset ℕ) (Y : InfSubNat) : IsClosed (ellentuckSet s Y) := by
  rw [ellentuckSet_eq_inter_infSubCylinder_infSubCube]
  exact (isClosed_infSubCylinder s).inter (isClosed_infSubCube _)

lemma ellentuckSet_eq_ellentuckSet_dropFinset (s : Finset ℕ) (Y : InfSubNat) :
    ellentuckSet s Y = ellentuckSet s (Y.dropFinset s) := by
  ext X
  exact and_congr_right fun hinit ↦ ⟨fun h _ ⟨hnX, hns⟩ ↦
    ⟨h ⟨hnX, hns⟩, fun _ ha ↦ hinit.lt_of_notMem ha hnX hns⟩, fun h _ hn ↦ (h hn).1⟩

lemma appendFinset_mem_ellentuckSet {s : Finset ℕ} {Y : InfSubNat}
    (h : FinsetLtInfSub s Y) : InfSubNat.appendFinset s Y ∈ ellentuckSet s Y :=
  ⟨InfSubNat.isNatInitialSegment_appendFinset h,
    fun _ ⟨hn, hns⟩ ↦ hn.elim (fun h' ↦ False.elim (hns h')) id⟩

lemma ellentuckSet_nonempty_of_finsetLtInfSub {s : Finset ℕ} {Y : InfSubNat}
    (h : FinsetLtInfSub s Y) : (ellentuckSet s Y).Nonempty :=
  ⟨InfSubNat.appendFinset s Y, appendFinset_mem_ellentuckSet h⟩

lemma ellentuckSet_nonempty (s : Finset ℕ) (Y : InfSubNat) : (ellentuckSet s Y).Nonempty := by
  rw [ellentuckSet_eq_ellentuckSet_dropFinset]
  exact ellentuckSet_nonempty_of_finsetLtInfSub (Y.finsetLtInfSub_dropFinset s)

lemma isNatInitialSegment_initialFinset_of_mem_infSubCylinder {s : Finset ℕ} {X : InfSubNat}
    (hX : X ∈ infSubCylinder s) {m : ℕ} (hm : s.card ≤ m) :
    IsNatInitialSegment s (X.initialFinset m : Set ℕ) := by
  have hs_eq : (↑s : Set ℕ) = {n : ℕ | n ∈ X ∧ n < X.enum s.card} :=
    isNatInitialSegment_coe_iff_eq_setOf_lt_enum_card.mp hX
  rcases hm.eq_or_lt with rfl | hlt
  · exact Or.inl (Set.ext fun n ↦ by
      rw [hs_eq, Set.mem_ofPred_eq, Finset.mem_coe, InfSubNat.mem_initialFinset])
  · refine Or.inr ⟨X.enum s.card, InfSubNat.mem_initialFinset.mpr
      ⟨X.enum_mem s.card, X.enum_lt_enum.mpr hlt⟩, Set.ext fun n ↦ ?_⟩
    simp only [hs_eq, mem_ofPred_eq, Finset.mem_coe, InfSubNat.mem_initialFinset]
    exact ⟨fun ⟨hnX, hnk⟩ ↦ ⟨⟨hnX, hnk.trans (X.enum_lt_enum.mpr hlt)⟩, hnk⟩,
      fun ⟨⟨hnX, _⟩, hnk⟩ ↦ ⟨hnX, hnk⟩⟩

lemma subset_initialFinset_of_mem_infSubCylinder {s : Finset ℕ} {X : InfSubNat}
    (hX : X ∈ infSubCylinder s) {m : ℕ} (hm : s.card ≤ m) : s ⊆ X.initialFinset m :=
  Finset.coe_subset.mp (isNatInitialSegment_initialFinset_of_mem_infSubCylinder hX hm).subset

lemma subset_initialFinset_of_mem_ellentuckSet {s : Finset ℕ} {Y X : InfSubNat}
    (hX : X ∈ ellentuckSet s Y) {m : ℕ} (hm : s.card ≤ m) : s ⊆ X.initialFinset m :=
  subset_initialFinset_of_mem_infSubCylinder hX.1 hm

lemma coe_initialFinset_subset_union_of_mem_ellentuckSet {s : Finset ℕ} {Y X : InfSubNat}
    (hX : X ∈ ellentuckSet s Y) (m : ℕ) :
    (X.initialFinset m : Set ℕ) ⊆ (s : Set ℕ) ∪ ↑Y :=
  fun n hn ↦ (em (n ∈ (s : Set ℕ))).imp_right fun hns ↦
    hX.2 ⟨(InfSubNat.mem_initialFinset.mp hn).1, hns⟩

lemma mem_ellentuckSet_initialFinset_dropFinset {s : Finset ℕ} {Y X : InfSubNat}
    (hX : X ∈ ellentuckSet s Y) {m : ℕ} (hm : s.card ≤ m) :
    X ∈ ellentuckSet (X.initialFinset m) (Y.dropFinset (X.initialFinset m)) := by
  have hst : s ⊆ X.initialFinset m := subset_initialFinset_of_mem_ellentuckSet hX hm
  refine ⟨X.isNatInitialSegment_initialFinset m, fun n ⟨hnX, hnt⟩ ↦ ?_⟩
  have hn_ge : X.enum m ≤ n :=
    le_of_not_gt fun hlt ↦ hnt (InfSubNat.mem_initialFinset.mpr ⟨hnX, hlt⟩)
  exact ⟨hX.2 ⟨hnX, fun hns ↦ hnt (hst hns)⟩,
    fun _ ha ↦ (InfSubNat.mem_initialFinset.mp ha).2.trans_le hn_ge⟩

lemma mem_ellentuckSet_dropFinset_of_mem_infSubCube_of_mem_infSubCylinder
    {W X : InfSubNat} {t : Finset ℕ} (hXW : X ∈ infSubCube W) (hXt : X ∈ infSubCylinder t) :
    X ∈ ellentuckSet t (W.dropFinset t) := by
  rw [← ellentuckSet_eq_ellentuckSet_dropFinset]
  exact ⟨hXt, fun _ hn ↦ hXW hn.1⟩

lemma ellentuckSet_initialFinset_dropFinset_subset {s : Finset ℕ} {Y X : InfSubNat}
    (hX : X ∈ ellentuckSet s Y) {m : ℕ} (hm : s.card ≤ m) :
    ellentuckSet (X.initialFinset m) (Y.dropFinset (X.initialFinset m)) ⊆ ellentuckSet s Y := by
  have hinit := isNatInitialSegment_initialFinset_of_mem_infSubCylinder hX.1 hm
  have hsub := coe_initialFinset_subset_union_of_mem_ellentuckSet hX m
  rintro W ⟨hW₁, hW₂⟩
  exact ⟨hinit.trans hW₁, fun n ⟨hnW, hns⟩ ↦
    (em (n ∈ (X.initialFinset m : Set ℕ))).elim (fun hnt ↦ (hsub hnt).resolve_left hns)
      (fun hnt ↦ (hW₂ ⟨hnW, hnt⟩).1)⟩

lemma dropFinset_initialFinset_subset_dropFinset {s : Finset ℕ} {Y X : InfSubNat}
    (hX : X ∈ ellentuckSet s Y) {m : ℕ} (hm : s.card ≤ m) :
    (X.dropFinset (X.initialFinset m) : Set ℕ) ⊆ (Y.dropFinset (X.initialFinset m) : Set ℕ) :=
  fun n hn ↦ (mem_ellentuckSet_initialFinset_dropFinset hX hm).2 ⟨hn.1, fun h ↦ (hn.2 n h).false⟩

namespace InfSubNat

/-- Canonical basis `{[s, Y] | s < Y}` of Mathias/Ellentuck sets. -/
def ellentuckBasis : Set (Set InfSubNat) :=
  {U : Set InfSubNat | ∃ (s : Finset ℕ) (Y : InfSubNat), FinsetLtInfSub s Y ∧ U = ellentuckSet s Y}

lemma ellentuckBasis_def :
    ellentuckBasis =
      {U : Set InfSubNat |
        ∃ (s : Finset ℕ) (Y : InfSubNat), FinsetLtInfSub s Y ∧ U = ellentuckSet s Y} := rfl

@[simp, grind =] lemma mem_ellentuckBasis_iff {U : Set InfSubNat} :
    U ∈ ellentuckBasis ↔
      ∃ (s : Finset ℕ) (Y : InfSubNat), FinsetLtInfSub s Y ∧ U = ellentuckSet s Y := Iff.rfl

/-- The **Ellentuck topology** on `InfSubNat`, generated by `InfSubNat.ellentuckBasis`. -/
@[instance_reducible]
def ellentuckTopology : TopologicalSpace InfSubNat := TopologicalSpace.generateFrom ellentuckBasis

lemma ellentuckTopology_def : ellentuckTopology = TopologicalSpace.generateFrom ellentuckBasis :=
  rfl

/-- `InfSubNat.ellentuckBasis` forms a topological basis of `InfSubNat.ellentuckTopology`. -/
theorem isTopologicalBasis_ellentuckBasis :
    @IsTopologicalBasis InfSubNat ellentuckTopology ellentuckBasis := by
  refine @IsTopologicalBasis.mk InfSubNat ellentuckTopology ellentuckBasis ?_ ?_ rfl
  · rintro _ ⟨s₁, Y₁, _, rfl⟩ _ ⟨s₂, Y₂, _, rfl⟩ X ⟨hX₁, hX₂⟩
    let m : ℕ := max s₁.card s₂.card
    let t : Finset ℕ := X.initialFinset m
    let Z : InfSubNat := X.dropFinset t
    refine ⟨ellentuckSet t Z, ⟨t, Z, X.finsetLtInfSub_dropFinset t, rfl⟩,
      mem_ellentuckSet_dropFinset_of_mem_infSubCube_of_mem_infSubCylinder
        (self_mem_infSubCube X) (X.isNatInitialSegment_initialFinset m),
      subset_inter ?_ ?_⟩
    · exact (ellentuckSet_mono_right t
        (dropFinset_initialFinset_subset_dropFinset hX₁ (le_max_left _ _))).trans
        (ellentuckSet_initialFinset_dropFinset_subset hX₁ (le_max_left _ _))
    · exact (ellentuckSet_mono_right t
        (dropFinset_initialFinset_subset_dropFinset hX₂ (le_max_right _ _))).trans
        (ellentuckSet_initialFinset_dropFinset_subset hX₂ (le_max_right _ _))
  · refine eq_univ_of_forall fun _ ↦ mem_sUnion.mpr ⟨Set.univ, ?_, trivial⟩
    refine ⟨∅, InfSubNat.univ, finsetLtInfSub_empty _, ?_⟩
    rw [ellentuckSet_univ, infSubCylinder_empty]

/-- Every Ellentuck basic set `[s, Y]` is open in `InfSubNat.ellentuckTopology`. -/
theorem isOpen_ellentuckTopology_ellentuckSet (s : Finset ℕ) (Y : InfSubNat) :
    @IsOpen InfSubNat ellentuckTopology (ellentuckSet s Y) := by
  rw [ellentuckSet_eq_ellentuckSet_dropFinset s Y]
  exact TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨s, Y.dropFinset s, Y.finsetLtInfSub_dropFinset s, rfl⟩

/-- `InfSubNat.ellentuckTopology` refines `InfSubNat.instTopologicalSpace`. -/
theorem ellentuckTopology_le_instTopologicalSpace : ellentuckTopology ≤ instTopologicalSpace := by
  rw [isTopologicalBasis_range_infSubCylinder.eq_generateFrom]
  refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
  rintro _ ⟨s, rfl⟩
  rw [← ellentuckSet_univ s]
  exact isOpen_ellentuckTopology_ellentuckSet s InfSubNat.univ

/-- Every Ellentuck basic set `[s, Y]` is clopen in `InfSubNat.ellentuckTopology`. -/
theorem isClopen_ellentuckTopology_ellentuckSet (s : Finset ℕ) (Y : InfSubNat) :
    @IsClopen InfSubNat ellentuckTopology (ellentuckSet s Y) :=
  ⟨(isClosed_ellentuckSet s Y).mono ellentuckTopology_le_instTopologicalSpace,
    isOpen_ellentuckTopology_ellentuckSet s Y⟩

/-- The infinite subset `{2 * n | n : ℕ} : InfSubNat` of even natural numbers. -/
def evens : InfSubNat :=
  ofStrictMono (fun n ↦ 2 * n) fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h Nat.zero_lt_two

lemma evens_def :
    evens =
      ofStrictMono (fun n ↦ 2 * n) fun _ _ h ↦ Nat.mul_lt_mul_of_pos_left h Nat.zero_lt_two := rfl

@[simp, grind =] lemma mem_evens_iff {n : ℕ} : n ∈ evens ↔ ∃ k : ℕ, 2 * k = n := Set.mem_range

/-- `infSubCube evens` is not open in the Polish topology on `InfSubNat`. -/
theorem not_isOpen_infSubCube_evens : ¬ IsOpen (infSubCube evens) := by
  intro hOpen
  obtain ⟨m, -, hm⟩ :=
    hOpen.exists_initialFinset_infSubCylinder_subset (self_mem_infSubCube evens) 0
  let s : Finset ℕ := evens.initialFinset m
  let Y : InfSubNat := Ici (2 * m + 1)
  have hEm : evens.enum m = 2 * m := congrFun (enum_ofStrictMono _ _) m
  have hsY : FinsetLtInfSub s Y := fun a ha b hb ↦ by
    have ha' : a < evens.enum m := (mem_initialFinset.mp ha).2
    have hb' : 2 * m + 1 ≤ b := mem_Ici.mp hb
    omega
  have hmem : appendFinset s Y ∈ infSubCube evens :=
    hm (ellentuckSet_subset_infSubCylinder s Y (appendFinset_mem_ellentuckSet hsY))
  have hodd : 2 * m + 1 ∈ evens :=
    hmem (mem_appendFinset_iff.mpr (Or.inr (mem_Ici.mpr le_rfl)))
  obtain ⟨k, hk⟩ := mem_evens_iff.mp hodd
  omega

/-- `InfSubNat.ellentuckTopology` is strictly finer than `InfSubNat.instTopologicalSpace`. -/
theorem ellentuckTopology_lt_instTopologicalSpace : ellentuckTopology < instTopologicalSpace := by
  refine lt_of_le_of_ne ellentuckTopology_le_instTopologicalSpace fun hEq ↦ ?_
  have hEll : @IsOpen InfSubNat ellentuckTopology (infSubCube evens) := by
    rw [← ellentuckSet_empty evens]
    exact isOpen_ellentuckTopology_ellentuckSet ∅ evens
  rw [hEq] at hEll
  exact not_isOpen_infSubCube_evens hEll

end InfSubNat

end EllentuckTopologyAndClopenBasis

end Descriptive
