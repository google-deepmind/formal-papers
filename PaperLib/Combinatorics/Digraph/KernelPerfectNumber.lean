module

public import PaperLib.Combinatorics.Digraph.KernelPerfect
public import PaperLib.Combinatorics.Digraph.TournamentColoring

/-!
# Independent Colorings, Kernel-Perfect Number, Coloring Hierarchy, and Iterated C₃-Blowups

This module develops independent-set colorings, the kernel-perfect number of a directed graph,
the directed coloring hierarchy comparing kernel-perfect number, dichromatic number, and
underlying chromatic number, weighted and cyclic-triangle blowup operations, and Neumann-Lara's
exponential growth bounds on iterated $C_3$-blowups:

1. **Independent-set colorings and underlying chromatic number**:
   `Digraph.IsIndepColoring`, `Digraph.IndepColorable`, `Digraph.eindepChromaticNumber`, and
   `Digraph.indepChromaticNumber`, with threshold, finiteness, induced-subdigraph, isomorphism,
   and converse APIs, together with exact bridges to `D.toSimpleGraphInclusive.Colorable` and
   `D.toSimpleGraphInclusive.chromaticNumber` under `Digraph.IsLoopless`.
2. **Kernel-perfect colorings and kernel-perfect number**:
   `Digraph.IsKernelPerfectColoring`, `Digraph.KernelPerfectColorable`,
   `Digraph.ekernelPerfectNumber`, and `Digraph.kernelPerfectNumber`, with partition and cover
   characterizations, `0`/`1` characterizations, threshold laws, induced monotonicity, and
   isomorphism invariance.
3. **Coloring hierarchy inequalities (`kp ≤ dchi ≤ chi` and `2 * kp ≤ chi + 1`)**:
   `Digraph.echromaticNumber_le_eindepChromaticNumber`,
   `Digraph.chromaticNumber_le_indepChromaticNumber`,
   `Digraph.ekernelPerfectNumber_le_echromaticNumber`,
   `Digraph.kernelPerfectNumber_le_chromaticNumber`, pairwise grouping of independent color classes
   (`Digraph.IndepColorable.kernelPerfectColorable_div_two_add`), and
   `Digraph.two_mul_kernelPerfectNumber_le_indepChromaticNumber_add_one`.
4. **Weighted blowups, $C_3$-blowups, and iterated $C_3^{\odot k}$**:
   `Digraph.weightedBlowup` with kernel-perfect pullback, `Digraph.cycThreeBlowup`,
   `Digraph.blowupIntoCycThree` with its fiber-avoidance characterization and exact recurrence
   `Digraph.kernelPerfectNumber_blowupIntoCycThree`, and `Digraph.iterCycThreeBlowup` satisfying
   `(3 / 2: ℝ) ^ k ≤ kp ≤ 2 * (3 / 2: ℝ) ^ k`.
5. **Domain-authentic witnesses and boundary sharpness**:
   directed `4`-cycle on `Fin 4` (`kp = 1`, `dchi = 2`, `chi = 2`), `cycTournamentFinThree`
   (`kp = 2`, `dchi = 2`, `chi = 3`), `iterCycThreeBlowup 2` (`kp = 3`), and looped
   `⊤: Digraph (Fin 1)` (`ekernelPerfectNumber = ⊤`, `kernelPerfectNumber = 0`).

### Boundary regimes
All coloring definitions, `ℕ∞`-valued invariants, and blowup / `KernelPerfectColorable`
characterizations hold on arbitrary `V: Type*`. Any self-loop forces `eindepChromaticNumber = ⊤`
and `ekernelPerfectNumber = ⊤` (whose `.toNat` projections default to `0`). Finite `ℕ`-valued
threshold, monotonicity, and hierarchy bounds therefore carry explicit `[Finite V]` and `IsLoopless`
guards. On `IsEmpty V`, every digraph has `0` for all extended and finite coloring invariants.

## Main declarations

- `Digraph.IsIndepColoring`, `Digraph.IndepColorable`, `Digraph.eindepChromaticNumber`,
  `Digraph.indepChromaticNumber`, `Digraph.IsLoopless.indepColorable_iff_colorable`,
  `Digraph.IsLoopless.eindepChromaticNumber_eq_chromaticNumber`,
  `Digraph.IsLoopless.indepChromaticNumber_eq_chromaticNumber_toNat`
- `Digraph.IsKernelPerfectColoring`, `Digraph.KernelPerfectColorable`,
  `Digraph.ekernelPerfectNumber`, `Digraph.kernelPerfectNumber`,
  `Digraph.kernelPerfectColorable_iff_exists_partition`,
  `Digraph.kernelPerfectColorable_iff_exists_cover`, `Digraph.kernelPerfectNumber_eq_zero_iff`,
  `Digraph.kernelPerfectNumber_eq_one_iff`
- `Digraph.echromaticNumber_le_eindepChromaticNumber`,
  `Digraph.chromaticNumber_le_indepChromaticNumber`,
  `Digraph.IsLoopless.chromaticNumber_le_toSimpleGraphInclusive`,
  `Digraph.ekernelPerfectNumber_le_echromaticNumber`,
  `Digraph.kernelPerfectNumber_le_chromaticNumber`,
  `Digraph.IndepColorable.kernelPerfectColorable_div_two_add`,
  `Digraph.two_mul_ekernelPerfectNumber_le_eindepChromaticNumber_add_one`,
  `Digraph.two_mul_kernelPerfectNumber_le_indepChromaticNumber_add_one`,
  `Digraph.IsLoopless.two_mul_kernelPerfectNumber_le_toSimpleGraphInclusive_add_one`
- `Digraph.weightedBlowup`, `Digraph.isKernelPerfectSet_preimage_fst`,
  `Digraph.KernelPerfectColorable.weightedBlowup`, `Digraph.kernelPerfectNumber_weightedBlowup_le`,
  `Digraph.cycThreeBlowup`, `Digraph.blowupIntoCycThree`,
  `Digraph.isKernelPerfectSet_blowupIntoCycThree_iff`,
  `Digraph.kernelPerfectNumber_blowupIntoCycThree`, `Digraph.iterCycThreeBlowup`,
  `Digraph.kernelPerfectNumber_iterCycThreeBlowup_zero`,
  `Digraph.kernelPerfectNumber_iterCycThreeBlowup_succ`,
  `Digraph.pow_three_div_two_le_kernelPerfectNumber_iterCycThreeBlowup`,
  `Digraph.kernelPerfectNumber_iterCycThreeBlowup_le`
- `Digraph.dirCycleFinFour`, `Digraph.kernelPerfectNumber_dirCycleFinFour`,
  `Digraph.chromaticNumber_dirCycleFinFour`, `Digraph.indepChromaticNumber_dirCycleFinFour`,
  `Digraph.kernelPerfectNumber_cycTournamentFinThree`,
  `Digraph.indepChromaticNumber_cycTournamentFinThree`,
  `Digraph.kernelPerfectNumber_iterCycThreeBlowup_two`,
  `Digraph.ekernelPerfectNumber_fin_one_top`, `Digraph.kernelPerfectNumber_fin_one_top`

## References

* Jiangdong Ai, Xiangzhou Liu, Fei Peng, *A variable version of the quasi-kernel conjecture*,
  arXiv:2406.04887 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Independent-Set Colorings and Underlying Chromatic Number -/

section IndepColoring
variable {V W : Type*}

/-- A vertex coloring `c : V → α` of a digraph `D` is an independent coloring if every color
class `c ⁻¹' {a}` is an independent set of `D`. -/
def IsIndepColoring (D : Digraph V) {α : Type*} (c : V → α) : Prop :=
  ∀ a : α, D.IsIndepSet (c ⁻¹' {a})

lemma isIndepColoring_def (D : Digraph V) {α : Type*} (c : V → α) :
    D.IsIndepColoring c = ∀ a : α, D.IsIndepSet (c ⁻¹' {a}) := rfl

@[grind =] theorem isIndepColoring_iff {D : Digraph V} {α : Type*} {c : V → α} :
    D.IsIndepColoring c ↔ ∀ a : α, D.IsIndepSet (c ⁻¹' {a}) := .rfl

/-- Pointwise adjacency characterization of `Digraph.IsIndepColoring`. -/
theorem isIndepColoring_iff_forall_adj_ne {D : Digraph V} {α : Type*} {c : V → α} :
    D.IsIndepColoring c ↔ ∀ ⦃u v : V⦄, D.Adj u v → c u ≠ c v := by
  simp only [isIndepColoring_iff, isIndepSet_iff, Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h u v huv hEq ↦ h (c u) rfl hEq.symm huv,
    fun h a u hu v hv huv ↦ h huv (hu.trans hv.symm)⟩

/-- Every digraph admitting an independent coloring is loopless. -/
theorem IsIndepColoring.isLoopless {D : Digraph V} {α : Type*} {c : V → α}
    (hc : D.IsIndepColoring c) : D.IsLoopless :=
  fun _ hvv ↦ isIndepColoring_iff_forall_adj_ne.mp hc hvv rfl

/-- Post-composing an independent coloring with an injective map yields an independent coloring. -/
theorem IsIndepColoring.comp_injective {D : Digraph V} {α β : Type*} {c : V → α}
    (hc : D.IsIndepColoring c) {f : α → β} (hf : Injective f) : D.IsIndepColoring (f ∘ c) :=
  isIndepColoring_iff_forall_adj_ne.mpr fun _ _ huv ↦
    hf.ne (isIndepColoring_iff_forall_adj_ne.mp hc huv)

/-- Restricting an independent coloring to an induced subdigraph yields an independent coloring.
-/
theorem IsIndepColoring.induce {D : Digraph V} {α : Type*} {c : V → α}
    (hc : D.IsIndepColoring c) (S : Set V) : (D.induce S).IsIndepColoring (fun x : S ↦ c x.val) :=
  isIndepColoring_iff_forall_adj_ne.mpr fun _ _ huv ↦
    isIndepColoring_iff_forall_adj_ne.mp hc (induce_adj.mp huv)

/-- Pulling back an independent coloring along a digraph isomorphism yields an independent
coloring. -/
theorem Iso.isIndepColoring_comp {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {α : Type*}
    {c : W → α} (hc : E.IsIndepColoring c) : D.IsIndepColoring (c ∘ φ) :=
  isIndepColoring_iff_forall_adj_ne.mpr fun _ _ huv ↦
    isIndepColoring_iff_forall_adj_ne.mp hc (φ.map_rel_iff.mpr huv)

/-- Arc reversal preserves and reflects independent colorings. -/
@[simp] theorem isIndepColoring_reverse_iff {D : Digraph V} {α : Type*} {c : V → α} :
    D.reverse.IsIndepColoring c ↔ D.IsIndepColoring c := by
  simp only [isIndepColoring_iff, isIndepSet_reverse_iff]

/-- Every independent coloring `c` of `D` induces a proper coloring of `D.toSimpleGraphInclusive`.
-/
def IsIndepColoring.toSimpleGraphColoring {D : Digraph V} {α : Type*} {c : V → α}
    (hc : D.IsIndepColoring c) : D.toSimpleGraphInclusive.Coloring α :=
  SimpleGraph.Coloring.mk c fun {_ _} huv ↦
    huv.2.elim (fun huvD ↦ isIndepColoring_iff_forall_adj_ne.mp hc huvD)
      fun hvuD ↦ (isIndepColoring_iff_forall_adj_ne.mp hc hvuD).symm

/-- In a loopless digraph `D`, `c` is an independent coloring of `D` iff it properly colors
`D.toSimpleGraphInclusive`. -/
theorem IsLoopless.isIndepColoring_iff_forall_toSimpleGraphInclusive {D : Digraph V}
    (hD : D.IsLoopless) {α : Type*} {c : V → α} :
    D.IsIndepColoring c ↔ ∀ ⦃u v : V⦄, D.toSimpleGraphInclusive.Adj u v → c u ≠ c v := by
  refine ⟨fun hc _ _ huv ↦ hc.toSimpleGraphColoring.valid huv, fun h ↦ ?_⟩
  exact isIndepColoring_iff_forall_adj_ne.mpr fun _ _ huv ↦ h ⟨hD.ne_of_adj huv, .inl huv⟩

/-- A digraph `D` is `n`-independently colorable if it admits an independent coloring with `Fin n`.
-/
def IndepColorable (D : Digraph V) (n : ℕ) : Prop := ∃ c : V → Fin n, D.IsIndepColoring c

lemma indepColorable_def (D : Digraph V) (n : ℕ) :
    D.IndepColorable n = ∃ c : V → Fin n, D.IsIndepColoring c := rfl

@[grind =] theorem indepColorable_iff {D : Digraph V} {n : ℕ} :
    D.IndepColorable n ↔ ∃ c : V → Fin n, D.IsIndepColoring c := .rfl

/-- `IndepColorable` is monotone in the number of colors. -/
theorem IndepColorable.mono {D : Digraph V} {m n : ℕ} (h : D.IndepColorable m) (hle : m ≤ n) :
    D.IndepColorable n :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hle ∘ c, hc.comp_injective (Fin.castLE_injective hle)⟩

/-- Every `n`-independently colorable digraph is loopless. -/
theorem IndepColorable.isLoopless {D : Digraph V} {n : ℕ} (h : D.IndepColorable n) :
    D.IsLoopless := let ⟨_, hc⟩ := h; hc.isLoopless

/-- Every digraph on an empty vertex type is `n`-independently colorable for every `n : ℕ`. -/
theorem IndepColorable.of_isEmpty [IsEmpty V] (D : Digraph V) (n : ℕ) : D.IndepColorable n :=
  ⟨isEmptyElim, fun _ u _ ↦ isEmptyElim u⟩

/-- A digraph is `0`-independently colorable if and only if its vertex type is empty. -/
@[simp] theorem indepColorable_zero_iff {D : Digraph V} : D.IndepColorable 0 ↔ IsEmpty V :=
  ⟨fun ⟨c, _⟩ ↦ Function.isEmpty c, fun _ ↦ .of_isEmpty D 0⟩

/-- A digraph is `1`-independently colorable if and only if it is the empty digraph `⊥`. -/
@[simp] theorem indepColorable_one_iff {D : Digraph V} : D.IndepColorable 1 ↔ D = ⊥ := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ?_⟩
  · ext u v
    exact ⟨fun huv ↦ (isIndepColoring_iff_forall_adj_ne.mp hc huv) (Subsingleton.elim (c u) (c v)),
      False.elim⟩
  · subst h
    exact ⟨fun _ ↦ 0, isIndepColoring_iff_forall_adj_ne.mpr fun _ _ hbot ↦ False.elim hbot⟩

/-- `IndepColorable` is hereditary under induced subdigraphs. -/
theorem IndepColorable.induce {D : Digraph V} {n : ℕ} (h : D.IndepColorable n) (S : Set V) :
    (D.induce S).IndepColorable n := let ⟨c, hc⟩ := h; ⟨fun x ↦ c x.val, hc.induce S⟩

/-- Digraph isomorphisms preserve and reflect `n`-independent colorability. -/
theorem Iso.indepColorable_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {n : ℕ} :
    D.IndepColorable n ↔ E.IndepColorable n :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ φ.symm, Iso.isIndepColoring_comp φ.symm hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ φ, Iso.isIndepColoring_comp φ hc⟩⟩

@[simp] theorem indepColorable_reverse_iff {D : Digraph V} {n : ℕ} :
    D.reverse.IndepColorable n ↔ D.IndepColorable n := by
  simp only [indepColorable_iff, isIndepColoring_reverse_iff]

/-- Every loopless digraph on a finite vertex type `V` is `(Nat.card V)`-independently colorable.
-/
theorem indepColorable_of_finite [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.IndepColorable (Nat.card V) := by
  cases nonempty_fintype V
  let e : V ≃ Fin (Nat.card V) :=
    (Fintype.equivFin V).trans (finCongr Nat.card_eq_fintype_card.symm)
  exact ⟨e, isIndepColoring_iff_forall_adj_ne.mpr fun _ _ huv hEq ↦
    hD.not_adj_self _ ((e.injective hEq) ▸ huv)⟩

/-- Every `n`-independent coloring of `D` yields a proper `n`-coloring of
`D.toSimpleGraphInclusive`. -/
theorem IndepColorable.colorable_toSimpleGraphInclusive {D : Digraph V} {n : ℕ}
    (h : D.IndepColorable n) : D.toSimpleGraphInclusive.Colorable n :=
  let ⟨_, hc⟩ := h; ⟨hc.toSimpleGraphColoring⟩

/-- In a loopless digraph `D`, `n`-independent colorability coincides with `n`-colorability of the
inclusive underlying simple graph `D.toSimpleGraphInclusive`. -/
theorem IsLoopless.indepColorable_iff_colorable {D : Digraph V} (hD : D.IsLoopless) {n : ℕ} :
    D.IndepColorable n ↔ D.toSimpleGraphInclusive.Colorable n :=
  ⟨IndepColorable.colorable_toSimpleGraphInclusive, fun ⟨C⟩ ↦
    ⟨C, (hD.isIndepColoring_iff_forall_toSimpleGraphInclusive).mpr fun _ _ huv ↦ C.valid huv⟩⟩

/-- Extended (`ℕ∞`) independent chromatic number of `D`: infimum of `n : ℕ∞` with
`D.IndepColorable n`. -/
noncomputable def eindepChromaticNumber (D : Digraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred D.IndepColorable, (n : ℕ∞)

lemma eindepChromaticNumber_def (D : Digraph V) :
    D.eindepChromaticNumber = ⨅ n ∈ Set.ofPred D.IndepColorable, (n : ℕ∞) := rfl

/-- The `ℕ`-valued independent chromatic number of a digraph `D`, defined as
`D.eindepChromaticNumber.toNat`. -/
noncomputable def indepChromaticNumber (D : Digraph V) : ℕ := D.eindepChromaticNumber.toNat

lemma indepChromaticNumber_def (D : Digraph V) :
    D.indepChromaticNumber = D.eindepChromaticNumber.toNat := rfl

/-- Lower-bound threshold characterization of `Digraph.eindepChromaticNumber`. -/
theorem le_eindepChromaticNumber_iff_indepColorable {D : Digraph V} {k : ℕ∞} :
    k ≤ D.eindepChromaticNumber ↔ ∀ n : ℕ, D.IndepColorable n → k ≤ (n : ℕ∞) := by
  simp [eindepChromaticNumber_def]

/-- Every `n`-independent coloring of `D` bounds `D.eindepChromaticNumber` above by `n`. -/
theorem IndepColorable.eindepChromaticNumber_le {D : Digraph V} {n : ℕ} (h : D.IndepColorable n) :
    D.eindepChromaticNumber ≤ n := biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

/-- If `D.IndepColorable n`, then `D.eindepChromaticNumber = (sInf {m | IndepColorable m} : ℕ)`.
-/
theorem IndepColorable.eindepChromaticNumber_eq_sInf {D : Digraph V} {n : ℕ}
    (h : D.IndepColorable n) :
    D.eindepChromaticNumber = (sInf {m : ℕ | D.IndepColorable m} : ℕ) := by
  rw [ENat.natCast_sInf ⟨n, h⟩, eindepChromaticNumber_def]

theorem eindepChromaticNumber_ne_top_iff {D : Digraph V} :
    D.eindepChromaticNumber ≠ ⊤ ↔ ∃ n : ℕ, D.IndepColorable n := by
  simp [eindepChromaticNumber_def]

/-- Upper-bound threshold characterization of `Digraph.eindepChromaticNumber`. -/
theorem eindepChromaticNumber_le_iff_indepColorable {D : Digraph V} {n : ℕ} :
    D.eindepChromaticNumber ≤ n ↔ D.IndepColorable n := by
  refine ⟨fun h ↦ ?_, IndepColorable.eindepChromaticNumber_le⟩
  obtain ⟨m, hm⟩ :=
    eindepChromaticNumber_ne_top_iff.mp (lt_of_le_of_lt h (ENat.natCast_lt_top n)).ne
  rw [hm.eindepChromaticNumber_eq_sInf, Nat.cast_le] at h
  exact (Nat.sInf_mem (s := {k : ℕ | D.IndepColorable k}) ⟨m, hm⟩).mono h

theorem eindepChromaticNumber_eq_add_one_iff {D : Digraph V} {n : ℕ} :
    D.eindepChromaticNumber = n + 1 ↔ D.IndepColorable (n + 1) ∧ ¬ D.IndepColorable n := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top n), ← not_le,
    eindepChromaticNumber_le_iff_indepColorable, ← Nat.cast_add_one,
    eindepChromaticNumber_le_iff_indepColorable]

/-- When `D.eindepChromaticNumber ≠ ⊤`, `D` is `D.indepChromaticNumber`-independently colorable.
-/
theorem indepColorable_indepChromaticNumber_of_ne_top {D : Digraph V}
    (h : D.eindepChromaticNumber ≠ ⊤) : D.IndepColorable D.indepChromaticNumber := by
  rw [← eindepChromaticNumber_le_iff_indepColorable, indepChromaticNumber_def, ENat.natCast_toNat h]

/-- Any digraph with a self-loop has `eindepChromaticNumber = ⊤`. -/
theorem eindepChromaticNumber_eq_top_of_not_isLoopless {D : Digraph V} (h : ¬ D.IsLoopless) :
    D.eindepChromaticNumber = ⊤ := by
  by_contra hne
  obtain ⟨_, hn⟩ := eindepChromaticNumber_ne_top_iff.mp hne
  exact h hn.isLoopless

/-- For a finite loopless digraph `D`, `D.eindepChromaticNumber ≠ ⊤`. -/
theorem eindepChromaticNumber_ne_top [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.eindepChromaticNumber ≠ ⊤ :=
  eindepChromaticNumber_ne_top_iff.mpr ⟨Nat.card V, indepColorable_of_finite hD⟩

/-- For a finite loopless digraph `D`, `(D.indepChromaticNumber : ℕ∞) = D.eindepChromaticNumber`.
-/
theorem natCast_indepChromaticNumber_eq_eindepChromaticNumber [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) : (D.indepChromaticNumber : ℕ∞) = D.eindepChromaticNumber :=
  ENat.natCast_toNat (eindepChromaticNumber_ne_top hD)

/-- For a finite loopless digraph `D`, `D.indepChromaticNumber ≤ n ↔ D.IndepColorable n`. -/
theorem indepChromaticNumber_le_iff_indepColorable [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {n : ℕ} : D.indepChromaticNumber ≤ n ↔ D.IndepColorable n := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_indepChromaticNumber_eq_eindepChromaticNumber hD,
    eindepChromaticNumber_le_iff_indepColorable]

/-- For finite loopless `D`, `k ≤ D.indepChromaticNumber ↔ ∀ n, D.IndepColorable n → k ≤ n`. -/
theorem le_indepChromaticNumber_iff_indepColorable [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ} :
    k ≤ D.indepChromaticNumber ↔ ∀ n : ℕ, D.IndepColorable n → k ≤ n := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_indepChromaticNumber_eq_eindepChromaticNumber hD,
    le_eindepChromaticNumber_iff_indepColorable]
  simp only [Nat.cast_le]

/-- Induced subdigraph monotonicity of `Digraph.eindepChromaticNumber`. -/
theorem eindepChromaticNumber_induce_le (D : Digraph V) (S : Set V) :
    (D.induce S).eindepChromaticNumber ≤ D.eindepChromaticNumber :=
  le_eindepChromaticNumber_iff_indepColorable.mpr fun _ hn ↦
    eindepChromaticNumber_le_iff_indepColorable.mpr (hn.induce S)

/-- Induced subdigraph monotonicity of `Digraph.indepChromaticNumber` for finite loopless
digraphs. -/
theorem indepChromaticNumber_induce_le [Finite V] {D : Digraph V} (hD : D.IsLoopless) (S : Set V) :
    (D.induce S).indepChromaticNumber ≤ D.indepChromaticNumber := by
  have hle := eindepChromaticNumber_induce_le D S
  rwa [← natCast_indepChromaticNumber_eq_eindepChromaticNumber (hD.induce S),
    ← natCast_indepChromaticNumber_eq_eindepChromaticNumber hD, Nat.cast_le] at hle

/-- Digraph isomorphisms preserve `eindepChromaticNumber`. -/
theorem Iso.eindepChromaticNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.eindepChromaticNumber = E.eindepChromaticNumber := by
  simp only [eindepChromaticNumber_def, Set.mem_ofPred_eq, φ.indepColorable_iff]

/-- Digraph isomorphisms preserve `indepChromaticNumber`. -/
theorem Iso.indepChromaticNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.indepChromaticNumber = E.indepChromaticNumber :=
  congrArg ENat.toNat φ.eindepChromaticNumber_eq

@[simp] theorem eindepChromaticNumber_reverse (D : Digraph V) :
    D.reverse.eindepChromaticNumber = D.eindepChromaticNumber := by
  simp only [eindepChromaticNumber_def, Set.mem_ofPred_eq, indepColorable_reverse_iff]

@[simp] theorem indepChromaticNumber_reverse (D : Digraph V) :
    D.reverse.indepChromaticNumber = D.indepChromaticNumber :=
  congrArg ENat.toNat (eindepChromaticNumber_reverse D)

@[simp] theorem eindepChromaticNumber_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.eindepChromaticNumber = 0 := nonpos_iff_eq_zero.mp <|
  (eindepChromaticNumber_le_iff_indepColorable (n := 0)).mpr (IndepColorable.of_isEmpty D 0)

@[simp] theorem indepChromaticNumber_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.indepChromaticNumber = 0 := by simp [indepChromaticNumber_def]

theorem eindepChromaticNumber_eq_zero_iff {D : Digraph V} :
    D.eindepChromaticNumber = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, eindepChromaticNumber_le_iff_indepColorable,
    indepColorable_zero_iff]

theorem eindepChromaticNumber_eq_one_iff {D : Digraph V} :
    D.eindepChromaticNumber = 1 ↔ D = ⊥ ∧ Nonempty V := by
  rw [eq_iff_le_not_lt, Order.lt_one_iff_nonpos, ← not_isEmpty_iff, ← Nat.cast_one,
    ← Nat.cast_zero, eindepChromaticNumber_le_iff_indepColorable,
    eindepChromaticNumber_le_iff_indepColorable, indepColorable_one_iff, indepColorable_zero_iff]

theorem indepChromaticNumber_eq_zero_iff [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.indepChromaticNumber = 0 ↔ IsEmpty V := by
  rw [← eindepChromaticNumber_eq_zero_iff,
    ← natCast_indepChromaticNumber_eq_eindepChromaticNumber hD]
  exact Nat.cast_eq_zero.symm

theorem indepChromaticNumber_eq_one_iff {D : Digraph V} :
    D.indepChromaticNumber = 1 ↔ D = ⊥ ∧ Nonempty V := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hne : D.eindepChromaticNumber ≠ ⊤ := by
      intro htop; rw [indepChromaticNumber_def, htop, ENat.toNat_top] at h; omega
    rw [← eindepChromaticNumber_eq_one_iff, ← ENat.natCast_toNat hne, ← indepChromaticNumber_def, h,
      Nat.cast_one]
  · simp [indepChromaticNumber_def, eindepChromaticNumber_eq_one_iff.mpr h]

/-- Unconditionally, `D.toSimpleGraphInclusive.chromaticNumber ≤ D.eindepChromaticNumber`. -/
theorem toSimpleGraphInclusive_chromaticNumber_le_eindepChromaticNumber (D : Digraph V) :
    D.toSimpleGraphInclusive.chromaticNumber ≤ D.eindepChromaticNumber :=
  le_eindepChromaticNumber_iff_indepColorable.mpr fun _ hn ↦
    hn.colorable_toSimpleGraphInclusive.chromaticNumber_le

/-- In a loopless digraph `D`, `D.eindepChromaticNumber` equals the chromatic number of
`D.toSimpleGraphInclusive`. -/
theorem IsLoopless.eindepChromaticNumber_eq_chromaticNumber {D : Digraph V} (hD : D.IsLoopless) :
    D.eindepChromaticNumber = D.toSimpleGraphInclusive.chromaticNumber := by
  refine le_antisymm ?_ D.toSimpleGraphInclusive_chromaticNumber_le_eindepChromaticNumber
  rw [SimpleGraph.chromaticNumber_eq_biInf]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  exact fun _ hm ↦ (hD.indepColorable_iff_colorable.mpr hm).eindepChromaticNumber_le

/-- In a loopless digraph `D`, `D.indepChromaticNumber` equals
`D.toSimpleGraphInclusive.chromaticNumber.toNat`. -/
theorem IsLoopless.indepChromaticNumber_eq_chromaticNumber_toNat {D : Digraph V}
    (hD : D.IsLoopless) : D.indepChromaticNumber = D.toSimpleGraphInclusive.chromaticNumber.toNat :=
  congrArg ENat.toNat hD.eindepChromaticNumber_eq_chromaticNumber

end IndepColoring

/-! ### 2. Kernel-Perfect Colorings and Kernel-Perfect Number -/

section KernelPerfectColoring
variable {V W : Type*}

/-- A vertex coloring `c : V → α` of a digraph `D` is kernel-perfect if every color class
`c ⁻¹' {a}` is a kernel-perfect set in `D`. -/
def IsKernelPerfectColoring (D : Digraph V) {α : Type*} (c : V → α) : Prop :=
  ∀ a : α, D.IsKernelPerfectSet (c ⁻¹' {a})

lemma isKernelPerfectColoring_def (D : Digraph V) {α : Type*} (c : V → α) :
    D.IsKernelPerfectColoring c = ∀ a : α, D.IsKernelPerfectSet (c ⁻¹' {a}) := rfl

@[grind =] theorem isKernelPerfectColoring_iff {D : Digraph V} {α : Type*} {c : V → α} :
    D.IsKernelPerfectColoring c ↔ ∀ a : α, D.IsKernelPerfectSet (c ⁻¹' {a}) := .rfl

/-- Every digraph admitting a kernel-perfect coloring is loopless. -/
theorem IsKernelPerfectColoring.isLoopless {D : Digraph V} {α : Type*} {c : V → α}
    (hc : D.IsKernelPerfectColoring c) : D.IsLoopless :=
  fun v ↦ (hc (c v)).not_adj_self rfl

/-- Post-composing a kernel-perfect coloring with an injective map preserves kernel-perfection. -/
theorem IsKernelPerfectColoring.comp_injective {D : Digraph V} {α β : Type*} {c : V → α}
    (hc : D.IsKernelPerfectColoring c) {f : α → β} (hf : Injective f) :
    D.IsKernelPerfectColoring (f ∘ c) := by
  intro b
  by_cases hb : ∃ a : α, f a = b
  · obtain ⟨a, rfl⟩ := hb
    have hpre : (f ∘ c) ⁻¹' {f a} = c ⁻¹' {a} := by ext v; simp [hf.eq_iff]
    exact hpre ▸ hc a
  · push Not at hb
    have hpre : (f ∘ c) ⁻¹' {b} = ∅ := by ext v; simpa using hb (c v)
    exact hpre ▸ isKernelPerfectSet_empty D

/-- Restricting a kernel-perfect coloring to an induced subdigraph yields a kernel-perfect
coloring. -/
theorem IsKernelPerfectColoring.induce {D : Digraph V} {α : Type*} {c : V → α}
    (hc : D.IsKernelPerfectColoring c) (S : Set V) :
    (D.induce S).IsKernelPerfectColoring (fun x : S ↦ c x.val) := fun a ↦ by
  rw [IsKernelPerfectSet.induce_iff]
  exact (hc a).mono (by rintro _ ⟨x, hx, rfl⟩; exact hx)

/-- Pulling back a kernel-perfect coloring along a digraph isomorphism preserves kernel-perfection.
-/
theorem Iso.isKernelPerfectColoring_comp {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {α : Type*}
    {c : W → α} (hc : E.IsKernelPerfectColoring c) : D.IsKernelPerfectColoring (c ∘ φ) := by
  intro a
  have him : φ '' ((c ∘ φ) ⁻¹' {a}) = c ⁻¹' {a} :=
    Set.image_preimage_eq (c ⁻¹' {a}) φ.surjective
  rw [← φ.isKernelPerfectSet_image_iff, him]
  exact hc a

/-- A digraph `D` is `n`-kernel-perfectly colorable if it admits a kernel-perfect coloring with
`Fin n`. -/
def KernelPerfectColorable (D : Digraph V) (n : ℕ) : Prop :=
  ∃ c : V → Fin n, D.IsKernelPerfectColoring c

lemma kernelPerfectColorable_def (D : Digraph V) (n : ℕ) :
    D.KernelPerfectColorable n = ∃ c : V → Fin n, D.IsKernelPerfectColoring c := rfl

@[grind =] theorem kernelPerfectColorable_iff {D : Digraph V} {n : ℕ} :
    D.KernelPerfectColorable n ↔ ∃ c : V → Fin n, D.IsKernelPerfectColoring c := .rfl

/-- `KernelPerfectColorable` is monotone in the number of colors. -/
theorem KernelPerfectColorable.mono {D : Digraph V} {m n : ℕ} (h : D.KernelPerfectColorable m)
    (hle : m ≤ n) : D.KernelPerfectColorable n :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hle ∘ c, hc.comp_injective (Fin.castLE_injective hle)⟩

/-- Every `n`-kernel-perfectly colorable digraph is loopless. -/
theorem KernelPerfectColorable.isLoopless {D : Digraph V} {n : ℕ}
    (h : D.KernelPerfectColorable n) : D.IsLoopless := let ⟨_, hc⟩ := h; hc.isLoopless

/-- Every digraph on an empty vertex type is `n`-kernel-perfectly colorable for every `n : ℕ`. -/
theorem KernelPerfectColorable.of_isEmpty [IsEmpty V] (D : Digraph V) (n : ℕ) :
    D.KernelPerfectColorable n := by
  refine ⟨isEmptyElim, fun a ↦ ?_⟩
  have hpre : (isEmptyElim : V → Fin n) ⁻¹' {a} = ∅ := Set.eq_empty_of_isEmpty _
  exact hpre ▸ isKernelPerfectSet_empty D

/-- A digraph is `0`-kernel-perfectly colorable if and only if its vertex type is empty. -/
@[simp] theorem kernelPerfectColorable_zero_iff {D : Digraph V} :
    D.KernelPerfectColorable 0 ↔ IsEmpty V :=
  ⟨fun ⟨c, _⟩ ↦ Function.isEmpty c, fun _ ↦ .of_isEmpty D 0⟩

/-- A digraph is `1`-kernel-perfectly colorable if and only if it is kernel-perfect. -/
@[simp] theorem kernelPerfectColorable_one_iff {D : Digraph V} :
    D.KernelPerfectColorable 1 ↔ D.IsKernelPerfect := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun hkp ↦ ⟨fun _ ↦ 0, fun _ ↦ ?_⟩⟩
  · have hpre : c ⁻¹' {0} = Set.univ := Set.eq_univ_iff_forall.mpr fun v ↦ Subsingleton.elim _ _
    exact isKernelPerfectSet_univ_iff.mp (hpre ▸ hc 0)
  · exact (isKernelPerfectSet_univ_iff.mpr hkp).mono (Set.subset_univ _)

/-- `KernelPerfectColorable` is hereditary under induced subdigraphs. -/
theorem KernelPerfectColorable.induce {D : Digraph V} {n : ℕ} (h : D.KernelPerfectColorable n)
    (S : Set V) : (D.induce S).KernelPerfectColorable n :=
  let ⟨c, hc⟩ := h; ⟨fun x ↦ c x.val, hc.induce S⟩

/-- Digraph isomorphisms preserve and reflect `n`-kernel-perfect colorability. -/
theorem Iso.kernelPerfectColorable_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {n : ℕ} :
    D.KernelPerfectColorable n ↔ E.KernelPerfectColorable n :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ φ.symm, Iso.isKernelPerfectColoring_comp φ.symm hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ φ, Iso.isKernelPerfectColoring_comp φ hc⟩⟩

/-- Every loopless digraph on a finite vertex type `V` is `(Nat.card V)`-kernel-perfectly
colorable. -/
theorem kernelPerfectColorable_of_finite [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.KernelPerfectColorable (Nat.card V) := by
  cases nonempty_fintype V
  let e : V ≃ Fin (Nat.card V) :=
    (Fintype.equivFin V).trans (finCongr Nat.card_eq_fintype_card.symm)
  refine ⟨e, fun a ↦ ?_⟩
  have hpre : e ⁻¹' {a} = {e.symm a} := by
    ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact e.eq_symm_apply.symm
  rw [hpre]
  exact (hD.isIndepSet_singleton (e.symm a)).isKernelPerfectSet

/-- Covering characterization of `Digraph.KernelPerfectColorable`: `D` is `n`-kernel-perfectly
colorable iff `V` is covered by `n` kernel-perfect sets (not necessarily disjoint). -/
theorem kernelPerfectColorable_iff_exists_cover {D : Digraph V} {n : ℕ} :
    D.KernelPerfectColorable n ↔
      ∃ P : Fin n → Set V, (⋃ i, P i) = Set.univ ∧ ∀ i, D.IsKernelPerfectSet (P i) := by
  classical
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun i ↦ c ⁻¹' {i}, by ext v; simp, hc⟩, fun ⟨P, hcov, hkp⟩ ↦ ?_⟩
  have hex : ∀ v : V, ∃ i : Fin n, v ∈ P i :=
    fun v ↦ Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ v)
  let c : V → Fin n := fun v ↦ (hex v).choose
  refine ⟨c, fun i ↦ (hkp i).mono fun v hv ↦ ?_⟩
  have hci : c v = i := hv
  exact hci ▸ (hex v).choose_spec

/-- Partition characterization of `Digraph.KernelPerfectColorable`: `D` is `n`-kernel-perfectly
colorable iff `V` partitions into `n` pairwise disjoint kernel-perfect sets. -/
theorem kernelPerfectColorable_iff_exists_partition {D : Digraph V} {n : ℕ} :
    D.KernelPerfectColorable n ↔
      ∃ P : Fin n → Set V, Pairwise (Disjoint on P) ∧
        (⋃ i, P i) = Set.univ ∧ ∀ i, D.IsKernelPerfectSet (P i) :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨fun i ↦ c ⁻¹' {i}, fun _ _ hij ↦
      Set.disjoint_left.mpr fun _ hvi hvj ↦ hij (hvi.symm.trans hvj), (by ext v; simp), hc⟩,
    fun ⟨P, _, hcov, hkp⟩ ↦ kernelPerfectColorable_iff_exists_cover.mpr ⟨P, hcov, hkp⟩⟩

/-- Extended (`ℕ∞`) kernel-perfect number of `D`: infimum of `n : ℕ∞` with
`D.KernelPerfectColorable n`. -/
noncomputable def ekernelPerfectNumber (D : Digraph V) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred D.KernelPerfectColorable, (n : ℕ∞)

lemma ekernelPerfectNumber_def (D : Digraph V) :
    D.ekernelPerfectNumber = ⨅ n ∈ Set.ofPred D.KernelPerfectColorable, (n : ℕ∞) := rfl

/-- The `ℕ`-valued kernel-perfect number of a digraph `D`, defined as
`D.ekernelPerfectNumber.toNat`. -/
noncomputable def kernelPerfectNumber (D : Digraph V) : ℕ := D.ekernelPerfectNumber.toNat

lemma kernelPerfectNumber_def (D : Digraph V) :
    D.kernelPerfectNumber = D.ekernelPerfectNumber.toNat := rfl

/-- Lower-bound threshold characterization of `Digraph.ekernelPerfectNumber`. -/
theorem le_ekernelPerfectNumber_iff_kernelPerfectColorable {D : Digraph V} {k : ℕ∞} :
    k ≤ D.ekernelPerfectNumber ↔ ∀ n : ℕ, D.KernelPerfectColorable n → k ≤ (n : ℕ∞) := by
  simp [ekernelPerfectNumber_def]

/-- Every `n`-kernel-perfect coloring of `D` bounds `D.ekernelPerfectNumber` above by `n`. -/
theorem KernelPerfectColorable.ekernelPerfectNumber_le {D : Digraph V} {n : ℕ}
    (h : D.KernelPerfectColorable n) : D.ekernelPerfectNumber ≤ n :=
  biInf_le (fun m : ℕ ↦ (m : ℕ∞)) h

/-- If `D.KernelPerfectColorable n`, then
`D.ekernelPerfectNumber = (sInf {m | KernelPerfectColorable m} : ℕ)`. -/
theorem KernelPerfectColorable.ekernelPerfectNumber_eq_sInf {D : Digraph V} {n : ℕ}
    (h : D.KernelPerfectColorable n) :
    D.ekernelPerfectNumber = (sInf {m : ℕ | D.KernelPerfectColorable m} : ℕ) := by
  rw [ENat.natCast_sInf ⟨n, h⟩, ekernelPerfectNumber_def]

theorem ekernelPerfectNumber_ne_top_iff {D : Digraph V} :
    D.ekernelPerfectNumber ≠ ⊤ ↔ ∃ n : ℕ, D.KernelPerfectColorable n := by
  simp [ekernelPerfectNumber_def]

/-- Upper-bound threshold characterization of `Digraph.ekernelPerfectNumber`. -/
theorem ekernelPerfectNumber_le_iff_kernelPerfectColorable {D : Digraph V} {n : ℕ} :
    D.ekernelPerfectNumber ≤ n ↔ D.KernelPerfectColorable n := by
  refine ⟨fun h ↦ ?_, KernelPerfectColorable.ekernelPerfectNumber_le⟩
  obtain ⟨m, hm⟩ := ekernelPerfectNumber_ne_top_iff.mp (lt_of_le_of_lt h (ENat.natCast_lt_top n)).ne
  rw [hm.ekernelPerfectNumber_eq_sInf, Nat.cast_le] at h
  exact (Nat.sInf_mem (s := {k : ℕ | D.KernelPerfectColorable k}) ⟨m, hm⟩).mono h

theorem ekernelPerfectNumber_eq_add_one_iff {D : Digraph V} {n : ℕ} :
    D.ekernelPerfectNumber = n + 1 ↔
      D.KernelPerfectColorable (n + 1) ∧ ¬ D.KernelPerfectColorable n := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top n), ← not_le,
    ekernelPerfectNumber_le_iff_kernelPerfectColorable, ← Nat.cast_add_one,
    ekernelPerfectNumber_le_iff_kernelPerfectColorable]

/-- When `D.ekernelPerfectNumber ≠ ⊤`, `D` is `D.kernelPerfectNumber`-kernel-perfectly colorable.
-/
theorem kernelPerfectColorable_kernelPerfectNumber_of_ne_top {D : Digraph V}
    (h : D.ekernelPerfectNumber ≠ ⊤) : D.KernelPerfectColorable D.kernelPerfectNumber := by
  rw [← ekernelPerfectNumber_le_iff_kernelPerfectColorable, kernelPerfectNumber_def,
    ENat.natCast_toNat h]

/-- Any digraph with a self-loop has `ekernelPerfectNumber = ⊤`. -/
theorem ekernelPerfectNumber_eq_top_of_not_isLoopless {D : Digraph V} (h : ¬ D.IsLoopless) :
    D.ekernelPerfectNumber = ⊤ := by
  by_contra hne
  obtain ⟨_, hn⟩ := ekernelPerfectNumber_ne_top_iff.mp hne
  exact h hn.isLoopless

/-- For a finite loopless digraph `D`, `D.ekernelPerfectNumber ≠ ⊤`. -/
theorem ekernelPerfectNumber_ne_top [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.ekernelPerfectNumber ≠ ⊤ :=
  ekernelPerfectNumber_ne_top_iff.mpr ⟨Nat.card V, kernelPerfectColorable_of_finite hD⟩

/-- For a finite loopless digraph `D`, `(D.kernelPerfectNumber : ℕ∞) = D.ekernelPerfectNumber`.
-/
theorem natCast_kernelPerfectNumber_eq_ekernelPerfectNumber [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) : (D.kernelPerfectNumber : ℕ∞) = D.ekernelPerfectNumber :=
  ENat.natCast_toNat (ekernelPerfectNumber_ne_top hD)

/-- For a finite loopless digraph `D`, `D.kernelPerfectNumber ≤ n ↔ D.KernelPerfectColorable n`.
-/
theorem kernelPerfectNumber_le_iff_kernelPerfectColorable [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {n : ℕ} : D.kernelPerfectNumber ≤ n ↔ D.KernelPerfectColorable n := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_kernelPerfectNumber_eq_ekernelPerfectNumber hD,
    ekernelPerfectNumber_le_iff_kernelPerfectColorable]

/-- For finite loopless `D`, `k ≤ D.kernelPerfectNumber ↔ ∀ n, D.KernelPerfectColorable n → k ≤ n`.
-/
theorem le_kernelPerfectNumber_iff_kernelPerfectColorable [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) {k : ℕ} :
    k ≤ D.kernelPerfectNumber ↔ ∀ n : ℕ, D.KernelPerfectColorable n → k ≤ n := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_kernelPerfectNumber_eq_ekernelPerfectNumber hD,
    le_ekernelPerfectNumber_iff_kernelPerfectColorable]
  simp only [Nat.cast_le]

/-- Partition formula for `Digraph.kernelPerfectNumber` on finite loopless digraphs. -/
theorem kernelPerfectNumber_eq_sInf_partition [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.kernelPerfectNumber =
      sInf {k : ℕ | ∃ P : Fin k → Set V, Pairwise (Disjoint on P) ∧
        (⋃ i, P i) = Set.univ ∧ ∀ i, D.IsKernelPerfectSet (P i)} := by
  have heq :
      {k : ℕ | D.KernelPerfectColorable k} =
        {k : ℕ | ∃ P : Fin k → Set V, Pairwise (Disjoint on P) ∧
          (⋃ i, P i) = Set.univ ∧ ∀ i, D.IsKernelPerfectSet (P i)} := by
    ext k; simp only [Set.mem_ofPred_eq, kernelPerfectColorable_iff_exists_partition]
  have hcast := (kernelPerfectColorable_of_finite hD).ekernelPerfectNumber_eq_sInf
  rw [← natCast_kernelPerfectNumber_eq_ekernelPerfectNumber hD] at hcast
  exact (Nat.cast_injective (R := ℕ∞) hcast).trans (congrArg sInf heq)

/-- Induced subdigraph monotonicity of `Digraph.ekernelPerfectNumber`. -/
theorem ekernelPerfectNumber_induce_le (D : Digraph V) (S : Set V) :
    (D.induce S).ekernelPerfectNumber ≤ D.ekernelPerfectNumber :=
  le_ekernelPerfectNumber_iff_kernelPerfectColorable.mpr fun _ hn ↦
    ekernelPerfectNumber_le_iff_kernelPerfectColorable.mpr (hn.induce S)

/-- Induced subdigraph monotonicity of `Digraph.kernelPerfectNumber` for finite loopless digraphs.
-/
theorem kernelPerfectNumber_induce_le [Finite V] {D : Digraph V} (hD : D.IsLoopless) (S : Set V) :
    (D.induce S).kernelPerfectNumber ≤ D.kernelPerfectNumber := by
  have hle := ekernelPerfectNumber_induce_le D S
  rwa [← natCast_kernelPerfectNumber_eq_ekernelPerfectNumber (hD.induce S),
    ← natCast_kernelPerfectNumber_eq_ekernelPerfectNumber hD, Nat.cast_le] at hle

/-- Digraph isomorphisms preserve `ekernelPerfectNumber`. -/
theorem Iso.ekernelPerfectNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.ekernelPerfectNumber = E.ekernelPerfectNumber := by
  simp only [ekernelPerfectNumber_def, Set.mem_ofPred_eq, φ.kernelPerfectColorable_iff]

/-- Digraph isomorphisms preserve `kernelPerfectNumber`. -/
theorem Iso.kernelPerfectNumber_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.kernelPerfectNumber = E.kernelPerfectNumber := congrArg ENat.toNat φ.ekernelPerfectNumber_eq

@[simp] theorem ekernelPerfectNumber_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.ekernelPerfectNumber = 0 := nonpos_iff_eq_zero.mp <|
  (ekernelPerfectNumber_le_iff_kernelPerfectColorable (n := 0)).mpr
    (KernelPerfectColorable.of_isEmpty D 0)

/-- Every digraph on an empty vertex type has `kernelPerfectNumber = 0`. -/
@[simp] theorem kernelPerfectNumber_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.kernelPerfectNumber = 0 := by simp [kernelPerfectNumber_def]

theorem ekernelPerfectNumber_eq_zero_iff {D : Digraph V} :
    D.ekernelPerfectNumber = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, ekernelPerfectNumber_le_iff_kernelPerfectColorable,
    kernelPerfectColorable_zero_iff]

theorem ekernelPerfectNumber_eq_one_iff {D : Digraph V} :
    D.ekernelPerfectNumber = 1 ↔ D.IsKernelPerfect ∧ Nonempty V := by
  rw [eq_iff_le_not_lt, Order.lt_one_iff_nonpos, ← not_isEmpty_iff, ← Nat.cast_one,
    ← Nat.cast_zero, ekernelPerfectNumber_le_iff_kernelPerfectColorable,
    ekernelPerfectNumber_le_iff_kernelPerfectColorable, kernelPerfectColorable_one_iff,
    kernelPerfectColorable_zero_iff]

/-- For a finite loopless digraph `D`, `D.kernelPerfectNumber = 0 ↔ IsEmpty V`. -/
theorem kernelPerfectNumber_eq_zero_iff [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.kernelPerfectNumber = 0 ↔ IsEmpty V := by
  rw [← ekernelPerfectNumber_eq_zero_iff, ← natCast_kernelPerfectNumber_eq_ekernelPerfectNumber hD]
  exact Nat.cast_eq_zero.symm

/-- On any vertex type `V`, `D.kernelPerfectNumber = 1 ↔ D.IsKernelPerfect ∧ Nonempty V`. -/
theorem kernelPerfectNumber_eq_one_iff {D : Digraph V} :
    D.kernelPerfectNumber = 1 ↔ D.IsKernelPerfect ∧ Nonempty V := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hne : D.ekernelPerfectNumber ≠ ⊤ := by
      intro htop; rw [kernelPerfectNumber_def, htop, ENat.toNat_top] at h; omega
    rw [← ekernelPerfectNumber_eq_one_iff, ← ENat.natCast_toNat hne, ← kernelPerfectNumber_def, h,
      Nat.cast_one]
  · simp [kernelPerfectNumber_def, ekernelPerfectNumber_eq_one_iff.mpr h]

end KernelPerfectColoring

/-! ### 3. Coloring Hierarchy Inequalities (`kp ≤ dchi ≤ chi` and `2 * kp ≤ chi + 1`) -/

section ColoringHierarchy
variable {V : Type*}

/-- Every independent coloring of a digraph is an acyclic coloring. -/
theorem IsIndepColoring.isAcyclicColoring {D : Digraph V} {α : Type*} {c : V → α}
    (hc : D.IsIndepColoring c) : D.IsAcyclicColoring c := fun a ↦ (hc a).isAcyclic_induce

/-- Every `n`-independent coloring yields an `n`-acyclic coloring. -/
theorem IndepColorable.acyclicColorable {D : Digraph V} {n : ℕ} (h : D.IndepColorable n) :
    D.AcyclicColorable n := let ⟨c, hc⟩ := h; ⟨c, hc.isAcyclicColoring⟩

/-- `D.echromaticNumber ≤ D.eindepChromaticNumber` on an arbitrary vertex type `V`. -/
theorem echromaticNumber_le_eindepChromaticNumber (D : Digraph V) :
    D.echromaticNumber ≤ D.eindepChromaticNumber :=
  le_eindepChromaticNumber_iff_indepColorable.mpr fun _ hn ↦
    hn.acyclicColorable.echromaticNumber_le

/-- `D.chromaticNumber ≤ D.indepChromaticNumber` for finite loopless digraphs. -/
theorem chromaticNumber_le_indepChromaticNumber [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.chromaticNumber ≤ D.indepChromaticNumber := by
  have hle := echromaticNumber_le_eindepChromaticNumber D
  rwa [← natCast_chromaticNumber_eq_echromaticNumber hD,
    ← natCast_indepChromaticNumber_eq_eindepChromaticNumber hD, Nat.cast_le] at hle

/-- In a loopless digraph `D`, `D.echromaticNumber ≤ D.toSimpleGraphInclusive.chromaticNumber`. -/
theorem IsLoopless.echromaticNumber_le_toSimpleGraphInclusive {D : Digraph V} (hD : D.IsLoopless) :
    D.echromaticNumber ≤ D.toSimpleGraphInclusive.chromaticNumber := by
  rw [← hD.eindepChromaticNumber_eq_chromaticNumber]
  exact echromaticNumber_le_eindepChromaticNumber D

/-- In a finite loopless digraph `D`,
`D.chromaticNumber ≤ D.toSimpleGraphInclusive.chromaticNumber.toNat`. -/
theorem IsLoopless.chromaticNumber_le_toSimpleGraphInclusive [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) : D.chromaticNumber ≤ D.toSimpleGraphInclusive.chromaticNumber.toNat := by
  rw [← hD.indepChromaticNumber_eq_chromaticNumber_toNat]
  exact chromaticNumber_le_indepChromaticNumber hD

/-- On a finite vertex type, every acyclic coloring is a kernel-perfect coloring. -/
theorem IsAcyclicColoring.isKernelPerfectColoring [Finite V] {D : Digraph V} {α : Type*}
    {c : V → α} (hc : D.IsAcyclicColoring c) : D.IsKernelPerfectColoring c :=
  fun a ↦ (hc a).isKernelPerfect

/-- On a finite vertex type, every `n`-acyclic coloring yields an `n`-kernel-perfect coloring. -/
theorem AcyclicColorable.kernelPerfectColorable [Finite V] {D : Digraph V} {n : ℕ}
    (h : D.AcyclicColorable n) : D.KernelPerfectColorable n :=
  let ⟨c, hc⟩ := h; ⟨c, hc.isKernelPerfectColoring⟩

/-- On a finite vertex type, `D.ekernelPerfectNumber ≤ D.echromaticNumber`. -/
theorem ekernelPerfectNumber_le_echromaticNumber [Finite V] (D : Digraph V) :
    D.ekernelPerfectNumber ≤ D.echromaticNumber :=
  le_echromaticNumber_iff_acyclicColorable.mpr fun _ hn ↦
    hn.kernelPerfectColorable.ekernelPerfectNumber_le

/-- For a finite loopless digraph `D`, `D.kernelPerfectNumber ≤ D.chromaticNumber`. -/
theorem kernelPerfectNumber_le_chromaticNumber [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.kernelPerfectNumber ≤ D.chromaticNumber := by
  have hle := ekernelPerfectNumber_le_echromaticNumber D
  rwa [← natCast_kernelPerfectNumber_eq_ekernelPerfectNumber hD,
    ← natCast_chromaticNumber_eq_echromaticNumber hD, Nat.cast_le] at hle

/-- **Bipartite pair-grouping lemma**: pairing independent color classes in a finite digraph `D`
turns any `m`-independent coloring into a `((m + 1) / 2)`-kernel-perfect coloring. -/
theorem IndepColorable.kernelPerfectColorable_div_two_add [Finite V] {D : Digraph V} {m : ℕ}
    (h : D.IndepColorable m) : D.KernelPerfectColorable ((m + 1) / 2) := by
  obtain ⟨c, hc⟩ := h
  let c' : V → Fin ((m + 1) / 2) := fun v ↦ ⟨(c v).val / 2, by have := (c v).isLt; omega⟩
  refine ⟨c', fun j ↦ ?_⟩
  let I₁ : Set V := {v : V | (c v).val = 2 * j.val}
  let I₂ : Set V := {v : V | (c v).val = 2 * j.val + 1}
  have hI₁ : D.IsIndepSet I₁ := fun u hu v hv hadj ↦
    isIndepColoring_iff_forall_adj_ne.mp hc hadj (Fin.ext (hu.trans hv.symm))
  have hI₂ : D.IsIndepSet I₂ := fun u hu v hv hadj ↦
    isIndepColoring_iff_forall_adj_ne.mp hc hadj (Fin.ext (hu.trans hv.symm))
  have hsub : c' ⁻¹' {j} ⊆ I₁ ∪ I₂ := by
    intro v hv
    have hv' : (c v).val / 2 = j.val := congrArg Fin.val hv
    change (c v).val = 2 * j.val ∨ (c v).val = 2 * j.val + 1
    omega
  exact (isKernelPerfectSet_union_of_isIndepSet hI₁ hI₂).mono hsub

/-- Any `(2 * k)`-independent coloring of a finite digraph yields a `k`-kernel-perfect coloring.
-/
theorem IndepColorable.kernelPerfectColorable_of_two_mul [Finite V] {D : Digraph V} {k : ℕ}
    (h : D.IndepColorable (2 * k)) : D.KernelPerfectColorable k := by
  have heq : (2 * k + 1) / 2 = k := by omega
  exact heq ▸ h.kernelPerfectColorable_div_two_add

/-- If `D` is finite loopless and `D.toSimpleGraphInclusive.Colorable (2 * k)`, then
`D.KernelPerfectColorable k`. -/
theorem IsLoopless.kernelPerfectColorable_of_toSimpleGraphInclusive_colorable_two_mul [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) {k : ℕ}
    (hcol : D.toSimpleGraphInclusive.Colorable (2 * k)) : D.KernelPerfectColorable k :=
  (hD.indepColorable_iff_colorable.mpr hcol).kernelPerfectColorable_of_two_mul

/-- On a finite vertex type, `2 * D.ekernelPerfectNumber ≤ D.eindepChromaticNumber + 1`. -/
theorem two_mul_ekernelPerfectNumber_le_eindepChromaticNumber_add_one [Finite V] (D : Digraph V) :
    2 * D.ekernelPerfectNumber ≤ D.eindepChromaticNumber + 1 := by
  by_cases htop : D.eindepChromaticNumber = ⊤
  · simp [htop]
  · have hcol := indepColorable_indepChromaticNumber_of_ne_top htop
    have hkp : D.ekernelPerfectNumber ≤ ((D.indepChromaticNumber + 1) / 2 : ℕ) :=
      hcol.kernelPerfectColorable_div_two_add.ekernelPerfectNumber_le
    calc
      2 * D.ekernelPerfectNumber
          ≤ 2 * (((D.indepChromaticNumber + 1) / 2 : ℕ) : ℕ∞) := mul_le_mul_right hkp 2
      _ = ((2 * ((D.indepChromaticNumber + 1) / 2) : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ ((D.indepChromaticNumber + 1 : ℕ) : ℕ∞) := by
        exact_mod_cast (by omega : 2 * ((D.indepChromaticNumber + 1) / 2) ≤
          D.indepChromaticNumber + 1)
      _ = D.eindepChromaticNumber + 1 := by
        rw [Nat.cast_add, Nat.cast_one, indepChromaticNumber_def, ENat.natCast_toNat htop]

/-- For a finite loopless digraph `D`, `2 * D.kernelPerfectNumber ≤ D.indepChromaticNumber + 1`.
-/
theorem two_mul_kernelPerfectNumber_le_indepChromaticNumber_add_one [Finite V] {D : Digraph V}
    (hD : D.IsLoopless) : 2 * D.kernelPerfectNumber ≤ D.indepChromaticNumber + 1 := by
  have hle := two_mul_ekernelPerfectNumber_le_eindepChromaticNumber_add_one D
  rw [← natCast_kernelPerfectNumber_eq_ekernelPerfectNumber hD,
    ← natCast_indepChromaticNumber_eq_eindepChromaticNumber hD] at hle
  exact_mod_cast hle

/-- For a finite loopless digraph `D`,
`2 * D.kernelPerfectNumber ≤ D.toSimpleGraphInclusive.chromaticNumber.toNat + 1`. -/
theorem IsLoopless.two_mul_kernelPerfectNumber_le_toSimpleGraphInclusive_add_one [Finite V]
    {D : Digraph V} (hD : D.IsLoopless) :
    2 * D.kernelPerfectNumber ≤ D.toSimpleGraphInclusive.chromaticNumber.toNat + 1 := by
  rw [← hD.indepChromaticNumber_eq_chromaticNumber_toNat]
  exact two_mul_kernelPerfectNumber_le_indepChromaticNumber_add_one hD

end ColoringHierarchy

/-! ### 4. Weighted Blowups, C₃-Blowups, and Iterated C₃-Blowups -/

section Blowups
variable {V : Type*}

/-- The weighted independent blowup `D.weightedBlowup w` of `D` replacing each vertex `v` by
`w v` pairwise nonadjacent clones `Fin (w v)`. -/
def weightedBlowup (D : Digraph V) (w : V → ℕ) : Digraph (Σ v : V, Fin (w v)) where
  Adj x y := D.Adj x.1 y.1

lemma weightedBlowup_def (D : Digraph V) (w : V → ℕ) :
    D.weightedBlowup w = ⟨fun x y ↦ D.Adj x.1 y.1⟩ := rfl

/-- Adjacency characterization for `Digraph.weightedBlowup`. -/
@[simp, grind =] theorem weightedBlowup_adj (D : Digraph V) (w : V → ℕ)
    (x y : Σ v : V, Fin (w v)) : (D.weightedBlowup w).Adj x y ↔ D.Adj x.1 y.1 := .rfl

/-- Weighted blowups preserve looplessness. -/
theorem IsLoopless.weightedBlowup {D : Digraph V} (hD : D.IsLoopless) (w : V → ℕ) :
    (D.weightedBlowup w).IsLoopless := fun x hx ↦ hD x.1 hx

/-- Preimages of kernel-perfect sets under `Sigma.fst` remain kernel-perfect in
`D.weightedBlowup w`. -/
theorem isKernelPerfectSet_preimage_fst {D : Digraph V} (w : V → ℕ) {P : Set V}
    (hP : D.IsKernelPerfectSet P) :
    (D.weightedBlowup w).IsKernelPerfectSet (Sigma.fst ⁻¹' P) := by
  have hsub_kp : ∀ S : Set (Σ v : V, Fin (w v)), S ⊆ Sigma.fst ⁻¹' P →
      ∃ K : Set S, ((D.weightedBlowup w).induce S).IsKernelSet K := by
    intro S hS
    let S₀ : Set V := Sigma.fst '' S
    have hS₀ : S₀ ⊆ P := by rintro v ⟨x, hx, rfl⟩; exact hS hx
    obtain ⟨K₀, hK₀⟩ := (hP.mono hS₀).exists_isKernelSet
    let K : Set S := {x : S | ⟨x.val.1, ⟨x.val, x.property, rfl⟩⟩ ∈ K₀}
    refine ⟨K, isKernelSet_iff_forall.mpr ⟨fun x hx y hy hxy ↦ ?_, fun u ↦ ?_⟩⟩
    · exact hK₀.isIndepSet hx hy (induce_adj.mpr ((weightedBlowup_adj D w x.val y.val).mp
        (induce_adj.mp hxy)))
    · rcases (isKernelSet_iff_forall.mp hK₀).2 ⟨u.val.1, ⟨u.val, u.property, rfl⟩⟩ with hu | ⟨v₀,
        hv₀, huv₀⟩
      · exact .inl hu
      · obtain ⟨y, hyS, hy_eq⟩ := v₀.property
        have hv_eq : (⟨y.1, ⟨y, hyS, rfl⟩⟩ : S₀) = v₀ := Subtype.ext hy_eq
        have hmem : (⟨y.1, ⟨y, hyS, rfl⟩⟩ : S₀) ∈ K₀ := hv_eq ▸ hv₀
        refine .inr ⟨⟨y, hyS⟩, hmem, induce_adj.mpr ?_⟩
        rw [weightedBlowup_adj, hy_eq]
        exact induce_adj.mp huv₀
  intro T
  obtain ⟨K, hK⟩ := hsub_kp (Subtype.val '' T) (by rintro _ ⟨x, -, rfl⟩; exact x.property)
  let ψ := (D.weightedBlowup w).isoInduceInduce (Sigma.fst ⁻¹' P) T
  exact ⟨ψ.symm '' K, (Iso.isKernelSet_image_iff (φ := ψ.symm)).mpr hK⟩

/-- Every `n`-kernel-perfect coloring of `D` lifts to `D.weightedBlowup w`. -/
theorem KernelPerfectColorable.weightedBlowup {D : Digraph V} (w : V → ℕ) {n : ℕ}
    (h : D.KernelPerfectColorable n) : (D.weightedBlowup w).KernelPerfectColorable n :=
  let ⟨c, hc⟩ := h; ⟨c ∘ Sigma.fst, fun a ↦ isKernelPerfectSet_preimage_fst w (hc a)⟩

/-- `(D.weightedBlowup w).ekernelPerfectNumber ≤ D.ekernelPerfectNumber`. -/
theorem ekernelPerfectNumber_weightedBlowup_le (D : Digraph V) (w : V → ℕ) :
    (D.weightedBlowup w).ekernelPerfectNumber ≤ D.ekernelPerfectNumber :=
  le_ekernelPerfectNumber_iff_kernelPerfectColorable.mpr fun _ hn ↦
    (hn.weightedBlowup w).ekernelPerfectNumber_le

/-- For a finite loopless digraph `D`, `(D.weightedBlowup w).kernelPerfectNumber ≤
D.kernelPerfectNumber`. -/
theorem kernelPerfectNumber_weightedBlowup_le [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    (w : V → ℕ) : (D.weightedBlowup w).kernelPerfectNumber ≤ D.kernelPerfectNumber := by
  have hle := ekernelPerfectNumber_weightedBlowup_le D w
  rwa [← natCast_kernelPerfectNumber_eq_ekernelPerfectNumber (hD.weightedBlowup w),
    ← natCast_kernelPerfectNumber_eq_ekernelPerfectNumber hD, Nat.cast_le] at hle

/-- The $C_3$-blowup `D.cycThreeBlowup` substituting `cycTournamentFinThree` for each vertex of
`D`. -/
def cycThreeBlowup (D : Digraph V) : Digraph (V × Fin 3) where
  Adj x y := (x.1 = y.1 ∧ cycTournamentFinThree.Adj x.2 y.2) ∨ D.Adj x.1 y.1

lemma cycThreeBlowup_def (D : Digraph V) :
    D.cycThreeBlowup =
      ⟨fun x y ↦ (x.1 = y.1 ∧ cycTournamentFinThree.Adj x.2 y.2) ∨ D.Adj x.1 y.1⟩ := rfl

/-- Adjacency characterization for `Digraph.cycThreeBlowup`. -/
@[simp, grind =] theorem cycThreeBlowup_adj (D : Digraph V) (x y : V × Fin 3) :
    D.cycThreeBlowup.Adj x y ↔
      (x.1 = y.1 ∧ cycTournamentFinThree.Adj x.2 y.2) ∨ D.Adj x.1 y.1 := .rfl

/-- Substituting `cycTournamentFinThree` for vertices of a loopless digraph preserves looplessness.
-/
theorem IsLoopless.cycThreeBlowup {D : Digraph V} (hD : D.IsLoopless) :
    D.cycThreeBlowup.IsLoopless := by
  rintro ⟨v, i⟩ (⟨-, hi⟩ | hv)
  · exact isTournament_cycTournamentFinThree.isLoopless i hi
  · exact hD v hv

/-- The lexicographic $C_3$-composition `D.blowupIntoCycThree := C_3 ⊙ D` substituting a copy of
`D` for each vertex of `cycTournamentFinThree`. -/
def blowupIntoCycThree (D : Digraph V) : Digraph (Fin 3 × V) where
  Adj x y := (x.1 = y.1 ∧ D.Adj x.2 y.2) ∨ cycTournamentFinThree.Adj x.1 y.1

lemma blowupIntoCycThree_def (D : Digraph V) :
    D.blowupIntoCycThree =
      ⟨fun x y ↦ (x.1 = y.1 ∧ D.Adj x.2 y.2) ∨ cycTournamentFinThree.Adj x.1 y.1⟩ := rfl

/-- Adjacency characterization for `Digraph.blowupIntoCycThree`. -/
@[simp, grind =] theorem blowupIntoCycThree_adj (D : Digraph V) (x y : Fin 3 × V) :
    D.blowupIntoCycThree.Adj x y ↔
      (x.1 = y.1 ∧ D.Adj x.2 y.2) ∨ cycTournamentFinThree.Adj x.1 y.1 := .rfl

/-- `D.blowupIntoCycThree` is loopless whenever `D` is loopless. -/
theorem IsLoopless.blowupIntoCycThree {D : Digraph V} (hD : D.IsLoopless) :
    D.blowupIntoCycThree.IsLoopless := by
  rintro ⟨i, v⟩ (⟨-, hv⟩ | hi)
  · exact hD v hv
  · exact isTournament_cycTournamentFinThree.isLoopless i hi

/-- `D.blowupIntoCycThree` is a tournament whenever `D` is a tournament. -/
theorem IsTournament.blowupIntoCycThree {D : Digraph V} (hD : D.IsTournament) :
    D.blowupIntoCycThree.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨hD.isLoopless.blowupIntoCycThree, ?_⟩
  rintro ⟨i, u⟩ ⟨j, v⟩ hne
  by_cases hij : i = j
  · subst hij
    have huv : u ≠ v := fun h ↦ hne (congrArg (Prod.mk i) h)
    have hloop := isTournament_cycTournamentFinThree.isLoopless i
    simp only [blowupIntoCycThree_adj, true_and, hloop, or_false]
    exact hD.adj_iff_not_adj huv
  · simp only [blowupIntoCycThree_adj, hij, Ne.symm hij, false_and, false_or]
    exact isTournament_cycTournamentFinThree.adj_iff_not_adj hij

/-- Lifting a kernel of a dominating fiber `a` in `D.blowupIntoCycThree.induce S`. -/
private theorem lift_kernel_in_fiber_blowupIntoCycThree {D : Digraph V} {S : Set (Fin 3 × V)}
    (a : Fin 3) (hKa_kp : D.IsKernelPerfectSet (Prod.mk a ⁻¹' S))
    (hdom : ∀ x ∈ S, x.1 = a ∨ (cycTournamentFinThree.Adj x.1 a ∧ (Prod.mk a ⁻¹' S).Nonempty)) :
    ∃ K : Set S, (D.blowupIntoCycThree.induce S).IsKernelSet K := by
  obtain ⟨Ka, hKa⟩ := hKa_kp.exists_isKernelSet
  let K : Set S := {x : S | ∃ y ∈ Ka, (a, y.val) = x.val}
  refine ⟨K, isKernelSet_iff_forall.mpr ⟨fun x hx y hy hxy ↦ ?_, fun u ↦ ?_⟩⟩
  · obtain ⟨x', hx', hxeq⟩ := hx; obtain ⟨y', hy', hyeq⟩ := hy
    have hxy' : D.blowupIntoCycThree.Adj (a, x'.val) (a, y'.val) := hxeq ▸ hyeq ▸ induce_adj.mp hxy
    rw [blowupIntoCycThree_adj] at hxy'
    rcases hxy' with ⟨-, hxyD⟩ | haa
    · exact hKa.isIndepSet hx' hy' (induce_adj.mpr hxyD)
    · exact isTournament_cycTournamentFinThree.isLoopless a haa
  · rcases hdom u.val u.property with hua | ⟨hcyc, hne⟩
    · have huS : u.val.2 ∈ Prod.mk a ⁻¹' S := by
        change (a, u.val.2) ∈ S; rw [← hua]; exact u.property
      rcases (isKernelSet_iff_forall.mp hKa).2 ⟨u.val.2, huS⟩ with huKa | ⟨y', hy', huy'⟩
      · exact .inl ⟨⟨u.val.2, huS⟩, huKa, Prod.ext hua.symm rfl⟩
      · refine .inr ⟨⟨(a, y'.val), y'.property⟩, ⟨y', hy', rfl⟩, induce_adj.mpr ?_⟩
        rw [blowupIntoCycThree_adj, hua]; exact .inl ⟨rfl, induce_adj.mp huy'⟩
    · have : Nonempty (Prod.mk a ⁻¹' S) := hne.to_subtype
      obtain ⟨ka₀, hka₀⟩ := hKa.nonempty
      refine .inr ⟨⟨(a, ka₀.val), ka₀.property⟩, ⟨ka₀, hka₀, rfl⟩, induce_adj.mpr ?_⟩
      rw [blowupIntoCycThree_adj]; exact .inr hcyc

/-- **Fiber-avoidance characterization for `blowupIntoCycThree`**: a subset `P : Set (Fin 3 × V)`
is kernel-perfect in `D.blowupIntoCycThree` iff `P` avoids at least one fiber `{i} × V` and every
fiber slice `Prod.mk i ⁻¹' P` is kernel-perfect in `D`. -/
theorem isKernelPerfectSet_blowupIntoCycThree_iff {D : Digraph V} {P : Set (Fin 3 × V)} :
    D.blowupIntoCycThree.IsKernelPerfectSet P ↔
      (∃ i : Fin 3, Prod.mk i ⁻¹' P = ∅) ∧ ∀ i : Fin 3, D.IsKernelPerfectSet (Prod.mk i ⁻¹' P) := by
  constructor
  · intro hP
    have hfib : ∀ i : Fin 3, D.IsKernelPerfectSet (Prod.mk i ⁻¹' P) := fun i ↦ by
      let e : (Prod.mk i ⁻¹' P : Set V) ≃ (Prod.mk i '' (Prod.mk i ⁻¹' P) : Set (Fin 3 × V)) :=
        { toFun := fun v ↦ ⟨(i, v.val), ⟨v.val, v.property, rfl⟩⟩
          invFun := fun x ↦ ⟨x.val.2, by
            obtain ⟨v, hv, hvx⟩ := x.property; exact (congrArg Prod.snd hvx) ▸ hv⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun x ↦ by
            dsimp
            obtain ⟨_, -, hvx⟩ := x.property
            have hfst : i = x.val.1 := congrArg Prod.fst hvx
            exact Subtype.ext (Prod.ext hfst rfl) }
      let φ : (D.induce (Prod.mk i ⁻¹' P)).Iso
          (D.blowupIntoCycThree.induce (Prod.mk i '' (Prod.mk i ⁻¹' P))) :=
        ⟨e, by
          intro u v
          simp only [e, Equiv.coe_fn_mk, induce_adj, blowupIntoCycThree_adj, true_and,
            isTournament_cycTournamentFinThree.isLoopless i, or_false]⟩
      exact φ.isKernelPerfect_iff.mpr (hP.mono (Set.image_preimage_subset (Prod.mk i) P))
    refine ⟨?_, hfib⟩
    by_contra hno
    push Not at hno
    choose f hf using hno
    let S : Set (Fin 3 × V) := Set.range fun i ↦ (i, f i)
    let eS : Fin 3 ≃ S :=
      { toFun := fun i ↦ ⟨(i, f i), ⟨i, rfl⟩⟩
        invFun := fun x ↦ x.val.1
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by
          dsimp
          obtain ⟨i, hi⟩ := x.property
          have hfst : i = x.val.1 := congrArg Prod.fst hi
          exact Subtype.ext (hfst ▸ hi) }
    let φ : cycTournamentFinThree.Iso (D.blowupIntoCycThree.induce S) :=
      ⟨eS, by
        intro i j
        simp only [eS, Equiv.coe_fn_mk, induce_adj]
        by_cases hij : i = j
        · subst hij
          exact iff_of_false (hP.not_adj_self (hf i))
            (isTournament_cycTournamentFinThree.isLoopless i)
        · simp only [blowupIntoCycThree_adj, hij, false_and, false_or]⟩
    exact not_isKernelPerfect_cycTournamentFinThree
      (φ.isKernelPerfect_iff.mpr (hP.mono (by rintro _ ⟨i, rfl⟩; exact hf i)))
  · rintro ⟨⟨i₀, hi₀⟩, hfib⟩ T
    let S : Set (Fin 3 × V) := Subtype.val '' T
    have hSP : S ⊆ P := by rintro _ ⟨x, -, rfl⟩; exact x.property
    have hfibS : ∀ i : Fin 3, D.IsKernelPerfectSet (Prod.mk i ⁻¹' S) :=
      fun i ↦ (hfib i).mono fun _ hv ↦ hSP hv
    have hfin : ∀ a b : Fin 3, b ≠ a → b = a + 1 ∨ b = a + 2 := by decide
    have hcover : ∀ x ∈ S, x.1 = i₀ + 1 ∨ x.1 = i₀ + 2 := fun x hx ↦
      hfin i₀ x.1 fun h ↦ by
        have hxP : x.2 ∈ Prod.mk i₀ ⁻¹' P := hSP (by rw [← h]; exact hx)
        rw [hi₀] at hxP; exact hxP
    have hadj_ab : cycTournamentFinThree.Adj (i₀ + 1) (i₀ + 2) := by fin_cases i₀ <;> decide
    have hS_kp : ∃ K : Set S, (D.blowupIntoCycThree.induce S).IsKernelSet K := by
      by_cases hne : (Prod.mk (i₀ + 2) ⁻¹' S).Nonempty
      · exact lift_kernel_in_fiber_blowupIntoCycThree (i₀ + 2) (hfibS (i₀ + 2)) fun x hx ↦
          (hcover x hx).elim (fun ha ↦ .inr ⟨ha ▸ hadj_ab, hne⟩) .inl
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact lift_kernel_in_fiber_blowupIntoCycThree (i₀ + 1) (hfibS (i₀ + 1)) fun x hx ↦
          .inl ((hcover x hx).resolve_right fun hb ↦ by
            have hxS : x.2 ∈ Prod.mk (i₀ + 2) ⁻¹' S := by
              change (i₀ + 2, x.2) ∈ S; rw [← hb]; exact hx
            rw [hne] at hxS; exact hxS)
    obtain ⟨K, hK⟩ := hS_kp
    let ψ := D.blowupIntoCycThree.isoInduceInduce P T
    exact ⟨ψ.symm '' K, (Iso.isKernelSet_image_iff (φ := ψ.symm)).mpr hK⟩

/-- An `m`-kernel-perfect coloring of `D` yields a `((3 * m + 1) / 2)`-kernel-perfect coloring
of `D.blowupIntoCycThree`. -/
theorem KernelPerfectColorable.blowupIntoCycThree {D : Digraph V} {m : ℕ}
    (h : D.KernelPerfectColorable m) :
    D.blowupIntoCycThree.KernelPerfectColorable ((3 * m + 1) / 2) := by
  obtain ⟨c, hc⟩ := h
  let colVal (i : Fin 3) (k : ℕ) : ℕ :=
    3 * (k / 2) +
      if k = 2 * (m / 2) then (if i = 2 then 1 else 0)
      else if k % 2 = 0 then (if i = 2 then 2 else 0)
      else (if i = 0 then 2 else 1)
  have hlt : ∀ (i : Fin 3) (v : V), colVal i (c v).val < (3 * m + 1) / 2 := fun i v ↦ by
    have hv := (c v).isLt; fin_cases i <;> dsimp [colVal] <;> split_ifs <;> omega
  let c' : Fin 3 × V → Fin ((3 * m + 1) / 2) := fun p ↦ ⟨colVal p.1 (c p.2).val, hlt p.1 p.2⟩
  refine ⟨c', fun a ↦ isKernelPerfectSet_blowupIntoCycThree_iff.mpr ⟨?_, fun i ↦ ?_⟩⟩
  · have hmod : ∃ i₀ : Fin 3, ∀ v : V, c' (i₀, v) ≠ a := by
      have ha : a.val % 3 = 0 ∨ a.val % 3 = 1 ∨ a.val % 3 = 2 := by omega
      rcases ha with h0 | h1 | h2
      · refine ⟨2, fun v hEq ↦ ?_⟩
        have hEq' : colVal 2 (c v).val = a.val := congrArg Fin.val hEq
        dsimp [colVal] at hEq'; split_ifs at hEq' <;> omega
      · refine ⟨0, fun v hEq ↦ ?_⟩
        have hEq' : colVal 0 (c v).val = a.val := congrArg Fin.val hEq
        dsimp [colVal] at hEq'; split_ifs at hEq' <;> omega
      · refine ⟨1, fun v hEq ↦ ?_⟩
        have hEq' : colVal 1 (c v).val = a.val := congrArg Fin.val hEq
        dsimp [colVal] at hEq'; split_ifs at hEq' <;> omega
    obtain ⟨i₀, hi₀⟩ := hmod
    exact ⟨i₀, Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ hi₀ v hv⟩
  · by_cases hem : (Prod.mk i ⁻¹' (c' ⁻¹' {a})).Nonempty
    · obtain ⟨v₀, hv₀⟩ := hem
      refine (hc (c v₀)).mono fun v hv ↦ Fin.ext ?_
      have hEq : colVal i (c v).val = colVal i (c v₀).val := congrArg Fin.val (hv.trans hv₀.symm)
      have hv1 := (c v).isLt; have hv2 := (c v₀).isLt
      fin_cases i <;> dsimp [colVal] at hEq <;> split_ifs at hEq <;> omega
    · rw [Set.not_nonempty_iff_eq_empty] at hem; exact hem ▸ isKernelPerfectSet_empty D

/-- Exact colorability equivalence for `D.blowupIntoCycThree`:
`D.blowupIntoCycThree` is `n`-kernel-perfectly colorable iff `D` is `m`-kernel-perfectly colorable
for some `m` with `(3 * m + 1) / 2 ≤ n`. -/
theorem kernelPerfectColorable_blowupIntoCycThree_iff {D : Digraph V} {n : ℕ} :
    D.blowupIntoCycThree.KernelPerfectColorable n ↔
      ∃ m : ℕ, D.KernelPerfectColorable m ∧ (3 * m + 1) / 2 ≤ n := by
  classical
  refine ⟨?_, fun ⟨m, hm, hle⟩ ↦ hm.blowupIntoCycThree.mono hle⟩
  rintro ⟨c, hc⟩
  choose avoid havoid_eq using fun a : Fin n ↦
    (isKernelPerfectSet_blowupIntoCycThree_iff.mp (hc a)).1
  let S : Fin 3 → Finset (Fin n) := fun i ↦ Finset.univ.filter fun a ↦ avoid a ≠ i
  have hsum : ∑ i : Fin 3, (S i).card = 2 * n := by
    calc
      ∑ i : Fin 3, (S i).card =
          ∑ i : Fin 3, ∑ a : Fin n, (if avoid a ≠ i then 1 else 0) := by
        simp only [S, Finset.card_filter]
      _ = ∑ a : Fin n, ∑ i : Fin 3, (if avoid a ≠ i then 1 else 0) := Finset.sum_comm
      _ = ∑ a : Fin n, 2 := Finset.sum_congr rfl fun a _ ↦ by
        rw [Fin.sum_univ_three]; generalize avoid a = x; fin_cases x <;> simp
      _ = 2 * n := by simp [mul_comm]
  have hex : ∃ i₀ : Fin 3, 3 * (S i₀).card ≤ 2 * n := by
    by_contra hno; push Not at hno
    have h3 : (S 0).card + (S 1).card + (S 2).card = 2 * n := by
      simpa [Fin.sum_univ_three, add_assoc] using hsum
    have h0 := hno 0; have h1 := hno 1; have h2 := hno 2; omega
  obtain ⟨i₀, hi₀⟩ := hex
  let e : Fin (S i₀).card ≃ S i₀ :=
    ((Fintype.equivFin (S i₀)).trans (finCongr (Fintype.card_coe (S i₀)))).symm
  have hcov : D.KernelPerfectColorable (S i₀).card := by
    refine kernelPerfectColorable_iff_exists_cover.mpr ⟨fun j ↦ Prod.mk i₀ ⁻¹' (c ⁻¹' {(e j).val}),
      ?_, fun j ↦ (isKernelPerfectSet_blowupIntoCycThree_iff.mp (hc (e j).val)).2 i₀⟩
    ext v
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    have hmem : c (i₀, v) ∈ S i₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hEq ↦ by
      have hv : v ∈ Prod.mk (avoid (c (i₀, v))) ⁻¹' (c ⁻¹' {c (i₀, v)}) := by
        change c (avoid (c (i₀, v)), v) = c (i₀, v); rw [hEq]
      rw [havoid_eq _] at hv; exact hv⟩
    exact ⟨e.symm ⟨c (i₀, v), hmem⟩, by simp⟩
  exact ⟨(S i₀).card, hcov, by omega⟩

/-- `D.blowupIntoCycThree.ekernelPerfectNumber = ⊤ ↔ D.ekernelPerfectNumber = ⊤`. -/
theorem ekernelPerfectNumber_blowupIntoCycThree_eq_top_iff (D : Digraph V) :
    D.blowupIntoCycThree.ekernelPerfectNumber = ⊤ ↔ D.ekernelPerfectNumber = ⊤ := by
  rw [← not_iff_not, ← ne_eq, ← ne_eq, ekernelPerfectNumber_ne_top_iff,
    ekernelPerfectNumber_ne_top_iff]
  simp only [kernelPerfectColorable_blowupIntoCycThree_iff]
  exact ⟨fun ⟨_, m, hm, _⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨(3 * m + 1) / 2, m, hm, le_rfl⟩⟩

/-- **Neumann-Lara blowup recurrence**: for any finite loopless digraph `D`,
`(D.blowupIntoCycThree).kernelPerfectNumber = (3 * D.kernelPerfectNumber + 1) / 2`. -/
theorem kernelPerfectNumber_blowupIntoCycThree [Finite V] {D : Digraph V} (hD : D.IsLoopless) :
    D.blowupIntoCycThree.kernelPerfectNumber = (3 * D.kernelPerfectNumber + 1) / 2 := by
  have hcol_D :=
    kernelPerfectColorable_kernelPerfectNumber_of_ne_top (ekernelPerfectNumber_ne_top hD)
  have hcol_B := kernelPerfectColorable_kernelPerfectNumber_of_ne_top
    (ekernelPerfectNumber_ne_top hD.blowupIntoCycThree)
  have hupper : D.blowupIntoCycThree.kernelPerfectNumber ≤ (3 * D.kernelPerfectNumber + 1) / 2 :=
    (kernelPerfectNumber_le_iff_kernelPerfectColorable hD.blowupIntoCycThree).mpr
      hcol_D.blowupIntoCycThree
  obtain ⟨m, hm, hle⟩ := kernelPerfectColorable_blowupIntoCycThree_iff.mp hcol_B
  have hD_le_m : D.kernelPerfectNumber ≤ m :=
    (le_kernelPerfectNumber_iff_kernelPerfectColorable hD).mp le_rfl m hm
  exact le_antisymm hupper (le_trans (by omega : (3 * D.kernelPerfectNumber + 1) / 2 ≤
    (3 * m + 1) / 2) hle)

/-- The iterated $C_3$-blowup family `iterCycThreeBlowup k := C_3^{\odot k}` on `Fin k → Fin 3`. -/
def iterCycThreeBlowup : (k : ℕ) → Digraph (Fin k → Fin 3)
  | 0 => ⊥
  | k + 1 =>
    { Adj := fun f g ↦
        (f 0 = g 0 ∧ (iterCycThreeBlowup k).Adj (Fin.tail f) (Fin.tail g)) ∨
          cycTournamentFinThree.Adj (f 0) (g 0) }

@[simp] theorem iterCycThreeBlowup_zero : iterCycThreeBlowup 0 = ⊥ := rfl

/-- Adjacency characterization for `iterCycThreeBlowup (k + 1)`. -/
@[simp, grind =] theorem iterCycThreeBlowup_succ_adj (k : ℕ) (f g : Fin (k + 1) → Fin 3) :
    (iterCycThreeBlowup (k + 1)).Adj f g ↔
      (f 0 = g 0 ∧ (iterCycThreeBlowup k).Adj (Fin.tail f) (Fin.tail g)) ∨
        cycTournamentFinThree.Adj (f 0) (g 0) := .rfl

/-- Canonical digraph isomorphism between `(iterCycThreeBlowup k).blowupIntoCycThree` and
`iterCycThreeBlowup (k + 1)` via `Fin.cons`. -/
def iterCycThreeBlowupSuccIso (k : ℕ) :
    (iterCycThreeBlowup k).blowupIntoCycThree.Iso (iterCycThreeBlowup (k + 1)) :=
  let e : (Fin 3 × (Fin k → Fin 3)) ≃ (Fin (k + 1) → Fin 3) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun f ↦ (f 0, Fin.tail f)
      left_inv := fun p ↦ by
        dsimp
        simp only [Fin.cons_zero, Fin.tail_cons]
      right_inv := Fin.cons_self_tail }
  ⟨e, by
    intro p q
    simp only [e, Equiv.coe_fn_mk, iterCycThreeBlowup_succ_adj, blowupIntoCycThree_adj,
      Fin.cons_zero, Fin.tail_cons]⟩

@[simp] theorem iterCycThreeBlowupSuccIso_apply (k : ℕ) (p : Fin 3 × (Fin k → Fin 3)) :
    iterCycThreeBlowupSuccIso k p = Fin.cons p.1 p.2 := rfl

@[simp] theorem iterCycThreeBlowupSuccIso_symm_apply (k : ℕ) (f : Fin (k + 1) → Fin 3) :
    (iterCycThreeBlowupSuccIso k).symm f = (f 0, Fin.tail f) := rfl

/-- Every iterated $C_3$-blowup `iterCycThreeBlowup k` is a tournament. -/
theorem isTournament_iterCycThreeBlowup (k : ℕ) : (iterCycThreeBlowup k).IsTournament := by
  induction k with
  | zero =>
    rw [iterCycThreeBlowup_zero, isTournament_iff_isLoopless_and_forall_ne]
    exact ⟨isLoopless_bot, fun u v hne ↦ (hne (Subsingleton.elim u v)).elim⟩
  | succ k ih => exact (iterCycThreeBlowupSuccIso k).isTournament_iff.mp ih.blowupIntoCycThree

/-- Every iterated $C_3$-blowup `iterCycThreeBlowup k` is loopless. -/
theorem isLoopless_iterCycThreeBlowup (k : ℕ) : (iterCycThreeBlowup k).IsLoopless :=
  (isTournament_iterCycThreeBlowup k).isLoopless

/-- `iterCycThreeBlowup 0` has extended kernel-perfect number `1`. -/
theorem ekernelPerfectNumber_iterCycThreeBlowup_zero :
    (iterCycThreeBlowup 0).ekernelPerfectNumber = 1 :=
  ekernelPerfectNumber_eq_one_iff.mpr
    ⟨(isAcyclic_bot (V := Fin 0 → Fin 3)).isKernelPerfect, ⟨Fin.elim0⟩⟩

/-- `iterCycThreeBlowup 0` has kernel-perfect number `1`. -/
theorem kernelPerfectNumber_iterCycThreeBlowup_zero :
    (iterCycThreeBlowup 0).kernelPerfectNumber = 1 :=
  kernelPerfectNumber_eq_one_iff.mpr
    ⟨(isAcyclic_bot (V := Fin 0 → Fin 3)).isKernelPerfect, ⟨Fin.elim0⟩⟩

/-- Exact recurrence for `(iterCycThreeBlowup (k + 1)).kernelPerfectNumber`. -/
theorem kernelPerfectNumber_iterCycThreeBlowup_succ (k : ℕ) :
    (iterCycThreeBlowup (k + 1)).kernelPerfectNumber =
      (3 * (iterCycThreeBlowup k).kernelPerfectNumber + 1) / 2 := by
  rw [← (iterCycThreeBlowupSuccIso k).kernelPerfectNumber_eq]
  exact kernelPerfectNumber_blowupIntoCycThree (isLoopless_iterCycThreeBlowup k)

/-- Exponential lower bound `(3 / 2 : ℝ) ^ k ≤ (iterCycThreeBlowup k).kernelPerfectNumber`. -/
theorem pow_three_div_two_le_kernelPerfectNumber_iterCycThreeBlowup (k : ℕ) :
    (3 / 2 : ℝ) ^ k ≤ ((iterCycThreeBlowup k).kernelPerfectNumber : ℝ) := by
  induction k with
  | zero => rw [kernelPerfectNumber_iterCycThreeBlowup_zero]; simp
  | succ k ih =>
    have hstep : 3 * (iterCycThreeBlowup k).kernelPerfectNumber ≤
        2 * (iterCycThreeBlowup (k + 1)).kernelPerfectNumber := by
      rw [kernelPerfectNumber_iterCycThreeBlowup_succ]; omega
    have hstepR : (3 / 2 : ℝ) * ((iterCycThreeBlowup k).kernelPerfectNumber : ℝ) ≤
        ((iterCycThreeBlowup (k + 1)).kernelPerfectNumber : ℝ) := by
      have hcast : (3 : ℝ) * ((iterCycThreeBlowup k).kernelPerfectNumber : ℝ) ≤
          2 * ((iterCycThreeBlowup (k + 1)).kernelPerfectNumber : ℝ) := by exact_mod_cast hstep
      linarith
    calc
      (3 / 2 : ℝ) ^ (k + 1) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ k := by ring
      _ ≤ (3 / 2 : ℝ) * ((iterCycThreeBlowup k).kernelPerfectNumber : ℝ) := by gcongr
      _ ≤ ((iterCycThreeBlowup (k + 1)).kernelPerfectNumber : ℝ) := hstepR

/-- Tight upper bound `(iterCycThreeBlowup k).kernelPerfectNumber ≤ 2 * (3 / 2 : ℝ) ^ k - 1`. -/
theorem kernelPerfectNumber_iterCycThreeBlowup_le_two_mul_sub_one (k : ℕ) :
    ((iterCycThreeBlowup k).kernelPerfectNumber : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k - 1 := by
  induction k with
  | zero => rw [kernelPerfectNumber_iterCycThreeBlowup_zero]; norm_num
  | succ k ih =>
    have hstep : 2 * (iterCycThreeBlowup (k + 1)).kernelPerfectNumber ≤
        3 * (iterCycThreeBlowup k).kernelPerfectNumber + 1 := by
      rw [kernelPerfectNumber_iterCycThreeBlowup_succ]; omega
    have hstepR : ((iterCycThreeBlowup (k + 1)).kernelPerfectNumber : ℝ) ≤
        (3 / 2 : ℝ) * ((iterCycThreeBlowup k).kernelPerfectNumber : ℝ) + 1 / 2 := by
      have hcast : (2 : ℝ) * ((iterCycThreeBlowup (k + 1)).kernelPerfectNumber : ℝ) ≤
          3 * ((iterCycThreeBlowup k).kernelPerfectNumber : ℝ) + 1 := by exact_mod_cast hstep
      linarith
    calc
      ((iterCycThreeBlowup (k + 1)).kernelPerfectNumber : ℝ)
          ≤ (3 / 2 : ℝ) * ((iterCycThreeBlowup k).kernelPerfectNumber : ℝ) + 1 / 2 := hstepR
      _ ≤ (3 / 2 : ℝ) * (2 * (3 / 2 : ℝ) ^ k - 1) + 1 / 2 := by gcongr
      _ = 2 * (3 / 2 : ℝ) ^ (k + 1) - 1 := by ring

/-- Exponential upper bound `(iterCycThreeBlowup k).kernelPerfectNumber ≤ 2 * (3 / 2 : ℝ) ^ k`. -/
theorem kernelPerfectNumber_iterCycThreeBlowup_le (k : ℕ) :
    ((iterCycThreeBlowup k).kernelPerfectNumber : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ k :=
  (kernelPerfectNumber_iterCycThreeBlowup_le_two_mul_sub_one k).trans (by linarith)

end Blowups

/-! ### 5. Domain-Authentic Witnesses and Boundary Sharpness -/

section Witnesses

/-- The directed `4`-cycle `0 → 1 → 2 → 3 → 0` on `Fin 4`. -/
def dirCycleFinFour : Digraph (Fin 4) where Adj u v := (u.val + 1) % 4 = v.val

lemma dirCycleFinFour_def :
    dirCycleFinFour = ⟨fun u v : Fin 4 ↦ (u.val + 1) % 4 = v.val⟩ := rfl

/-- Adjacency characterization for `dirCycleFinFour`. -/
@[simp, grind =] theorem dirCycleFinFour_adj (u v : Fin 4) :
    dirCycleFinFour.Adj u v ↔ (u.val + 1) % 4 = v.val := .rfl

/-- Decidable adjacency instance for `dirCycleFinFour`. -/
instance instDecidableRelDirCycleFinFourAdj : DecidableRel dirCycleFinFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.val + 1) % 4 = v.val))

/-- `dirCycleFinFour` is loopless. -/
theorem isLoopless_dirCycleFinFour : dirCycleFinFour.IsLoopless := by
  intro v hv; fin_cases v <;> simp at hv

/-- `dirCycleFinFour` is kernel-perfect (its underlying simple graph is bipartite). -/
theorem isKernelPerfect_dirCycleFinFour : dirCycleFinFour.IsKernelPerfect := by
  have hbip : dirCycleFinFour.toSimpleGraphInclusive.IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk (fun u : Fin 4 ↦ ⟨u.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      fun {u v} huv hEq ↦ ?_⟩
    rcases huv.2 with h | h <;> fin_cases u <;> fin_cases v <;> simp_all
  exact hbip.isKernelPerfect_of_isLoopless isLoopless_dirCycleFinFour

/-- On `Fin 4`, `dirCycleFinFour` has `kernelPerfectNumber = 1`. -/
theorem kernelPerfectNumber_dirCycleFinFour : dirCycleFinFour.kernelPerfectNumber = 1 :=
  kernelPerfectNumber_eq_one_iff.mpr ⟨isKernelPerfect_dirCycleFinFour, inferInstance⟩

/-- On `Fin 4`, `dirCycleFinFour` has `chromaticNumber = 2` (separating `kp = 1` from `dchi = 2`).
-/
theorem chromaticNumber_dirCycleFinFour : dirCycleFinFour.chromaticNumber = 2 := by
  have hcol2 : dirCycleFinFour.AcyclicColorable 2 := by
    let c : Fin 4 → Fin 2 := fun i ↦ if i.val < 3 then 0 else 1
    refine ⟨c, fun a ↦ ?_⟩
    rw [isAcyclic_iff_exists_linearOrder]
    refine ⟨inferInstance, fun u v huv ↦ ?_⟩
    rw [induce_adj] at huv
    have hu := u.property; have hv := v.property
    simp only [Set.mem_preimage, Set.mem_singleton_iff, c] at hu hv
    fin_cases a
    · rcases u with ⟨u, _⟩; rcases v with ⟨v, _⟩
      fin_cases u <;> fin_cases v <;> simp_all [Fin.lt_def]
    · rcases u with ⟨u, _⟩; rcases v with ⟨v, _⟩
      fin_cases u <;> fin_cases v <;> simp_all
  have hnot1 : ¬ dirCycleFinFour.AcyclicColorable 1 := by
    rw [acyclicColorable_one_iff, isAcyclic_iff]; push Not
    refine ⟨0, (((TransGen.single (by decide : dirCycleFinFour.Adj 0 1)).tail
      (by decide : dirCycleFinFour.Adj 1 2)).tail (by decide : dirCycleFinFour.Adj 2 3)).tail
      (by decide : dirCycleFinFour.Adj 3 0)⟩
  have heq : dirCycleFinFour.echromaticNumber = 2 :=
    (echromaticNumber_eq_add_one_iff (n := 1)).mpr ⟨hcol2, hnot1⟩
  simp [chromaticNumber_def, heq]

/-- On `Fin 4`, `dirCycleFinFour` has `indepChromaticNumber = 2`. -/
theorem indepChromaticNumber_dirCycleFinFour : dirCycleFinFour.indepChromaticNumber = 2 := by
  have hcol2 : dirCycleFinFour.IndepColorable 2 := by
    refine ⟨fun u ↦ ⟨u.val % 2, Nat.mod_lt _ (by norm_num)⟩,
      isIndepColoring_iff_forall_adj_ne.mpr fun u v huv hEq ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all
  have hnot1 : ¬ dirCycleFinFour.IndepColorable 1 := by
    rw [indepColorable_one_iff]; intro h
    have hadj : dirCycleFinFour.Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have heq : dirCycleFinFour.eindepChromaticNumber = 2 :=
    (eindepChromaticNumber_eq_add_one_iff (n := 1)).mpr ⟨hcol2, hnot1⟩
  simp [indepChromaticNumber_def, heq]

/-- `cycTournamentFinThree` has `ekernelPerfectNumber = 2`. -/
theorem ekernelPerfectNumber_cycTournamentFinThree :
    cycTournamentFinThree.ekernelPerfectNumber = 2 := by
  have hcol2 : cycTournamentFinThree.KernelPerfectColorable 2 :=
    (echromaticNumber_le_iff_acyclicColorable.mp
      echromaticNumber_cycTournamentFinThree.le).kernelPerfectColorable
  have hnot1 : ¬ cycTournamentFinThree.KernelPerfectColorable 1 := by
    rw [kernelPerfectColorable_one_iff]; exact not_isKernelPerfect_cycTournamentFinThree
  exact (ekernelPerfectNumber_eq_add_one_iff (n := 1)).mpr ⟨hcol2, hnot1⟩

/-- `cycTournamentFinThree` has `kernelPerfectNumber = 2` (matching `dchi = 2`). -/
theorem kernelPerfectNumber_cycTournamentFinThree :
    cycTournamentFinThree.kernelPerfectNumber = 2 := by
  simp [kernelPerfectNumber_def, ekernelPerfectNumber_cycTournamentFinThree]

/-- `cycTournamentFinThree` has `eindepChromaticNumber = 3`. -/
theorem eindepChromaticNumber_cycTournamentFinThree :
    cycTournamentFinThree.eindepChromaticNumber = 3 := by
  rw [isTournament_cycTournamentFinThree.isLoopless.eindepChromaticNumber_eq_chromaticNumber,
    isTournament_cycTournamentFinThree.isOrientationOf_top.toSimpleGraphInclusive_eq,
    SimpleGraph.chromaticNumber_top, Fintype.card_fin]
  rfl

/-- `cycTournamentFinThree` has `indepChromaticNumber = 3` (separating `dchi = 2` from `chi = 3`
and attaining equality in `2 * kp ≤ chi + 1`). -/
theorem indepChromaticNumber_cycTournamentFinThree :
    cycTournamentFinThree.indepChromaticNumber = 3 := by
  simp [indepChromaticNumber_def, eindepChromaticNumber_cycTournamentFinThree]

/-- `iterCycThreeBlowup 2` has `kernelPerfectNumber = 3`. -/
theorem kernelPerfectNumber_iterCycThreeBlowup_two :
    (iterCycThreeBlowup 2).kernelPerfectNumber = 3 := by
  rw [kernelPerfectNumber_iterCycThreeBlowup_succ 1,
    kernelPerfectNumber_iterCycThreeBlowup_succ 0, kernelPerfectNumber_iterCycThreeBlowup_zero]

/-- `iterCycThreeBlowup 2` has `ekernelPerfectNumber = 3`. -/
theorem ekernelPerfectNumber_iterCycThreeBlowup_two :
    (iterCycThreeBlowup 2).ekernelPerfectNumber = 3 := by
  rw [← natCast_kernelPerfectNumber_eq_ekernelPerfectNumber (isLoopless_iterCycThreeBlowup 2),
    kernelPerfectNumber_iterCycThreeBlowup_two, Nat.cast_ofNat]

/-- Boundary witness: the looped singleton digraph `⊤ : Digraph (Fin 1)` has
`ekernelPerfectNumber = ⊤` and `kernelPerfectNumber = 0`. -/
theorem ekernelPerfectNumber_fin_one_top :
    (⊤ : Digraph (Fin 1)).ekernelPerfectNumber = ⊤ :=
  ekernelPerfectNumber_eq_top_of_not_isLoopless fun h ↦ h 0 trivial

/-- Boundary witness: the looped singleton digraph `⊤ : Digraph (Fin 1)` has
`kernelPerfectNumber = 0` (via `ENat.toNat ⊤ = 0`). -/
theorem kernelPerfectNumber_fin_one_top :
    (⊤ : Digraph (Fin 1)).kernelPerfectNumber = 0 := by
  simp [kernelPerfectNumber_def, ekernelPerfectNumber_fin_one_top]

end Witnesses

end Digraph
