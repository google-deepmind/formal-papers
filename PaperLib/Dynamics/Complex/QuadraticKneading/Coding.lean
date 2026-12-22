module

public import PaperLib.Dynamics.Circle.DyadicArc

/-!
# Quadratic Kneading Symbolic Codings, Discontinuity Locus, and Branch Maps

Symbolic codings of the angle-doubling map `circleMulMap 2` on `UnitAddCircle` associated with
parameter angles and wake intervals $[a, b]_{\mathbb{S}}$: open three-symbol codings
`angleCodingCirc`, one-sided binary codings `angleCodingPlus`/`angleCodingMinus`, three-symbol
wake codings `wakeCoding`, cylinder sets `cylinderSet`, exact floor/ceiling kneading parity
criteria, and inverse branches on closures of wake pieces.

## Main declarations
- Alphabets: `PaperLib.Dynamics.BinarySymbol`, `PaperLib.Dynamics.BinarySymbol.opp`,
  `PaperLib.Dynamics.OpenSymbol`, `PaperLib.Dynamics.BinarySymbol.toOpen`,
  `PaperLib.Dynamics.WakeSymbol`, `PaperLib.Dynamics.BinarySymbol.toWake`.
- Arcs & partition pieces: `PaperLib.Dynamics.circleIco`, `PaperLib.Dynamics.circleIoc`,
  `PaperLib.Dynamics.openStep`, `PaperLib.Dynamics.plusStep`, `PaperLib.Dynamics.minusStep`,
  `PaperLib.Dynamics.wakePieceA`, `PaperLib.Dynamics.wakePieceB`, `PaperLib.Dynamics.wakePiece`,
  `PaperLib.Dynamics.piOne`, `PaperLib.Dynamics.piZero`, `PaperLib.Dynamics.wakeStep`,
  `PaperLib.Dynamics.plusStep_eq_minusStep_iff_circleMulMap_ne`,
  `PaperLib.Dynamics.wakeStep_eq_toWake_iff`, `PaperLib.Dynamics.openStep_ne_iff_mem_piZero`,
  `PaperLib.Dynamics.plusStep_ne_minusStep_iff_mem_piZero`,
  `PaperLib.Dynamics.minusStep_eq_plusStep_iff_notMem_interior_piZero`.
- Codings & discontinuity locus: `PaperLib.Dynamics.angleCodingCirc`,
  `PaperLib.Dynamics.angleCodingPlus`, `PaperLib.Dynamics.angleCodingMinus`,
  `PaperLib.Dynamics.wakeCoding`, `PaperLib.Dynamics.cylinderSet`, `PaperLib.Dynamics.discLocus`,
  `PaperLib.Dynamics.preimageBoundary`, `PaperLib.Dynamics.discLocus_eq_iUnion_preimage_piOne`,
  `PaperLib.Dynamics.mem_discLocus_iff_exists_wakeCoding_star`,
  `PaperLib.Dynamics.mem_discLocus_iff_angleCodingPlus_ne_angleCodingMinus`.
- Kneading parity: `PaperLib.Dynamics.mem_Ioo_floor_ceil_iff`,
  `PaperLib.Dynamics.mem_Ioc_floor_floor_iff`, `PaperLib.Dynamics.angleCodingPlus_apply_eq_B_iff`,
  `PaperLib.Dynamics.angleCodingMinus_apply_eq_B_iff`,
  `PaperLib.Dynamics.angleCodingPlus_self_eq_B_iff`,
  `PaperLib.Dynamics.angleCodingMinus_self_eq_B_iff`,
  `PaperLib.Dynamics.angleCodingPlus_eq_angleCodingMinus_iff_even_card_Ioo`,
  `PaperLib.Dynamics.angleCodingPlus_eq_angleCodingPlus_iff_even_card_Ioc`.
- Branches & Basilica witnesses: `PaperLib.Dynamics.injOn_circleMulMap_closure_wakePiece`,
  `PaperLib.Dynamics.image_circleMulMap_closure_wakePiece`, `PaperLib.Dynamics.wakeInvBranch`,
  `PaperLib.Dynamics.wakeBranchHomeomorph`, `PaperLib.Dynamics.one_third_mem_piOne_basilica`,
  `PaperLib.Dynamics.zero_notMem_discLocus_basilica`,
  `PaperLib.Dynamics.one_sixth_mem_discLocus_basilica`,
  `PaperLib.Dynamics.angleCodingPlus_basilica_zero`,
  `PaperLib.Dynamics.angleCodingPlus_basilica_one`.

## References
- J. Milnor, *Dynamics in One Complex Variable*, 3rd ed., Annals of Mathematics Studies 160,
  Princeton University Press, 2006 (ISBN 978-0-691-12488-9).
- W. Thurston, *On the Geometry and Dynamics of Iterated Rational Maps*, in *Complex Dynamics*,
  A K Peters/CRC Press, 2009, pp. 3–130 (DOI: 10.1201/b10617-3).
- D. Schleicher, *Internal Addresses of the Mandelbrot Set and Galois Groups of Polynomials*,
  Arnold Math. J. 3 (2016), no. 1, 1–35 (DOI: 10.1007/s40598-016-0042-x).
* Yutaka Ishii, Thomas Richards, *Pseudo-monodromy and the Mandelbrot set*, arXiv:2405.02204
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics
open _root_.Dynamics Function Set

/-! ### Symbol alphabets -/

section SymbolAlphabets
/-- Two-letter kneading alphabet $\{A, B\}$. -/
inductive BinarySymbol where | A | B deriving DecidableEq, Repr

/-- Finite enumeration of `BinarySymbol`. -/
instance instFintypeBinarySymbol : Fintype BinarySymbol :=
  ⟨{BinarySymbol.A, BinarySymbol.B}, fun c ↦ by cases c <;> decide⟩

/-- Discrete topology on `BinarySymbol`. -/
instance instTopologicalSpaceBinarySymbol : TopologicalSpace BinarySymbol := ⊥

/-- Witness that `BinarySymbol` carries the discrete topology. -/
instance instDiscreteTopologyBinarySymbol : DiscreteTopology BinarySymbol := ⟨rfl⟩

/-- Three-letter open-partition alphabet $\{A, B, \circ\}$. -/
inductive OpenSymbol where | A | B | circ deriving DecidableEq, Repr

/-- Finite enumeration of `OpenSymbol`. -/
instance instFintypeOpenSymbol : Fintype OpenSymbol :=
  ⟨{OpenSymbol.A, OpenSymbol.B, OpenSymbol.circ}, fun c ↦ by cases c <;> decide⟩

/-- Three-letter wake-partition alphabet $\{A, B, \star\}$. -/
inductive WakeSymbol where | A | B | star deriving DecidableEq, Repr

/-- Finite enumeration of `WakeSymbol`. -/
instance instFintypeWakeSymbol : Fintype WakeSymbol :=
  ⟨{WakeSymbol.A, WakeSymbol.B, WakeSymbol.star}, fun c ↦ by cases c <;> decide⟩

/-- Involution swapping $A$ and $B$ in `BinarySymbol`. -/
def BinarySymbol.opp : BinarySymbol → BinarySymbol | .A => .B | .B => .A

lemma BinarySymbol.opp_def : BinarySymbol.opp = fun | .A => .B | .B => .A := by rfl

@[simp, grind =] lemma BinarySymbol.opp_A : BinarySymbol.opp .A = .B := by rfl

@[simp, grind =] lemma BinarySymbol.opp_B : BinarySymbol.opp .B = .A := by rfl

@[simp, grind =] lemma BinarySymbol.opp_opp (c : BinarySymbol) : c.opp.opp = c := by cases c <;> rfl

@[simp] theorem BinarySymbol.opp_ne_self (c : BinarySymbol) : c.opp ≠ c := by cases c <;> decide

theorem BinarySymbol.eq_or_eq_opp (c d : BinarySymbol) : c = d ∨ c = d.opp := by
  cases c <;> cases d <;> decide

theorem BinarySymbol.ne_iff_eq_opp {c d : BinarySymbol} : c ≠ d ↔ c = d.opp := by
  cases c <;> cases d <;> decide

theorem BinarySymbol.opp_injective : Injective BinarySymbol.opp := fun c d h ↦ by
  cases c <;> cases d <;> simp_all

/-- Canonical inclusion of `BinarySymbol` into `OpenSymbol`. -/
def BinarySymbol.toOpen : BinarySymbol → OpenSymbol | .A => .A | .B => .B

lemma BinarySymbol.toOpen_def : BinarySymbol.toOpen = fun | .A => .A | .B => .B := by rfl

@[simp, grind =] lemma BinarySymbol.toOpen_A : BinarySymbol.A.toOpen = .A := by rfl

@[simp, grind =] lemma BinarySymbol.toOpen_B : BinarySymbol.B.toOpen = .B := by rfl

theorem BinarySymbol.toOpen_injective : Injective BinarySymbol.toOpen := fun c d h ↦ by
  cases c <;> cases d <;> simp_all

@[simp] theorem BinarySymbol.toOpen_ne_circ (c : BinarySymbol) : c.toOpen ≠ .circ := by
  cases c <;> decide

/-- Canonical inclusion of `BinarySymbol` into `WakeSymbol`. -/
def BinarySymbol.toWake : BinarySymbol → WakeSymbol | .A => .A | .B => .B

lemma BinarySymbol.toWake_def : BinarySymbol.toWake = fun | .A => .A | .B => .B := by rfl

@[simp, grind =] lemma BinarySymbol.toWake_A : BinarySymbol.A.toWake = .A := by rfl

@[simp, grind =] lemma BinarySymbol.toWake_B : BinarySymbol.B.toWake = .B := by rfl

theorem BinarySymbol.toWake_injective : Injective BinarySymbol.toWake := fun c d h ↦ by
  cases c <;> cases d <;> simp_all

@[simp] theorem BinarySymbol.toWake_ne_star (c : BinarySymbol) : c.toWake ≠ .star := by
  cases c <;> decide
end SymbolAlphabets

/-! ### Half-open circle arcs -/

section HalfOpenCircleArcs
/-- Half-open circle arc $[a, b)_{\mathbb{S}} = e([a, b))$ on `UnitAddCircle`. -/
def circleIco (a b : ℝ) : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ico a b

lemma circleIco_def (a b : ℝ) : circleIco a b = ((↑) : ℝ → UnitAddCircle) '' Ico a b := by rfl

@[grind =] lemma mem_circleIco_iff (a b : ℝ) (z : UnitAddCircle) :
    z ∈ circleIco a b ↔ ∃ x ∈ Ico a b, (x : UnitAddCircle) = z := Iff.rfl

/-- Half-open circle arc $(a, b]_{\mathbb{S}} = e((a, b])$ on `UnitAddCircle`. -/
def circleIoc (a b : ℝ) : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Ioc a b

lemma circleIoc_def (a b : ℝ) : circleIoc a b = ((↑) : ℝ → UnitAddCircle) '' Ioc a b := by rfl

@[grind =] lemma mem_circleIoc_iff (a b : ℝ) (z : UnitAddCircle) :
    z ∈ circleIoc a b ↔ ∃ x ∈ Ioc a b, (x : UnitAddCircle) = z := Iff.rfl

@[simp] theorem circleIco_eq_empty_of_le {a b : ℝ} (hba : b ≤ a) : circleIco a b = ∅ := by
  rw [circleIco_def, Ico_eq_empty_of_le hba, image_empty]

@[simp] theorem circleIoc_eq_empty_of_le {a b : ℝ} (hba : b ≤ a) : circleIoc a b = ∅ := by
  rw [circleIoc_def, Ioc_eq_empty_of_le hba, image_empty]

@[simp] theorem circleIco_add_int (a b : ℝ) (k : ℤ) :
    circleIco (a + k) (b + k) = circleIco a b := by
  ext z; simp only [mem_circleIco_iff, mem_Ico]
  exact ⟨fun ⟨x, ⟨h1, h2⟩, h⟩ ↦ ⟨x - k, ⟨by linarith, by linarith⟩,
      (UnitAddCircle.coe_sub_int x k).trans h⟩,
    fun ⟨x, ⟨h1, h2⟩, h⟩ ↦ ⟨x + k, ⟨by linarith, by linarith⟩,
      (UnitAddCircle.coe_add_int x k).trans h⟩⟩

@[simp] theorem circleIoc_add_int (a b : ℝ) (k : ℤ) :
    circleIoc (a + k) (b + k) = circleIoc a b := by
  ext z; simp only [mem_circleIoc_iff, mem_Ioc]
  exact ⟨fun ⟨x, ⟨h1, h2⟩, h⟩ ↦ ⟨x - k, ⟨by linarith, by linarith⟩,
      (UnitAddCircle.coe_sub_int x k).trans h⟩,
    fun ⟨x, ⟨h1, h2⟩, h⟩ ↦ ⟨x + k, ⟨by linarith, by linarith⟩,
      (UnitAddCircle.coe_add_int x k).trans h⟩⟩

theorem circleIoo_subset_circleIco (a b : ℝ) : circleIoo a b ⊆ circleIco a b :=
  image_mono Ioo_subset_Ico_self

theorem circleIco_subset_circleIcc (a b : ℝ) : circleIco a b ⊆ circleIcc a b :=
  image_mono Ico_subset_Icc_self

theorem circleIoo_subset_circleIoc (a b : ℝ) : circleIoo a b ⊆ circleIoc a b :=
  image_mono Ioo_subset_Ioc_self

theorem circleIoc_subset_circleIcc (a b : ℝ) : circleIoc a b ⊆ circleIcc a b :=
  image_mono Ioc_subset_Icc_self

theorem circleIco_eq_univ_of_one_le {a b : ℝ} (hab : 1 ≤ b - a) : circleIco a b = Set.univ :=
  circleIco_def a b ▸ eq_univ_of_subset (image_mono (Ico_subset_Ico_right (by linarith)))
    (AddCircle.coe_image_Ico_eq 1 a)

theorem circleIoc_eq_univ_of_one_le {a b : ℝ} (hab : 1 ≤ b - a) : circleIoc a b = Set.univ := by
  refine eq_univ_iff_forall.mpr fun z ↦ QuotientAddGroup.induction_on z fun x ↦ ?_
  exact (mem_circleIoc_iff a b _).mpr ⟨x - ⌈x - b⌉,
    ⟨by linarith [Int.ceil_lt_add_one (x - b)], by linarith [Int.le_ceil (x - b)]⟩,
    UnitAddCircle.coe_sub_int x _⟩

theorem circleIco_union_circleIco {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    circleIco a b ∪ circleIco b c = circleIco a c := by
  rw [circleIco_def, circleIco_def, circleIco_def, ← image_union, Ico_union_Ico_eq_Ico hab hbc]

theorem circleIoc_union_circleIoc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    circleIoc a b ∪ circleIoc b c = circleIoc a c := by
  rw [circleIoc_def, circleIoc_def, circleIoc_def, ← image_union, Ioc_union_Ioc_eq_Ioc hab hbc]

private lemma eq_of_coe_eq_of_abs_sub_lt_one {x y : ℝ} (h1 : -1 < x - y) (h2 : x - y < 1)
    (hxy : (x : UnitAddCircle) = (y : UnitAddCircle)) : x = y := by
  obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub x y).mp hxy
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
  have hk2 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero] at hk; linarith

private lemma coe_mem_image_iff_of_subset_Ico {p x : ℝ} {s : Set ℝ}
    (hs : s ⊆ Ico p (p + 1)) (hx : x ∈ Ico p (p + 1)) :
    (x : UnitAddCircle) ∈ ((↑) : ℝ → UnitAddCircle) '' s ↔ x ∈ s :=
  ⟨fun ⟨_, hy, h⟩ ↦ UnitAddCircle.injOn_coe_Ico p (hs hy) hx h ▸ hy,
    fun h ↦ ⟨x, h, rfl⟩⟩

private lemma exists_lift_Ico (p : ℝ) (z : UnitAddCircle) :
    ∃ x ∈ Ico p (p + 1), (x : UnitAddCircle) = z :=
  ⟨(AddCircle.equivIco (1 : ℝ) p z : ℝ), (AddCircle.equivIco (1 : ℝ) p z).property,
    AddCircle.coe_equivIco⟩

private lemma disjoint_circleIoo_circleIcc_of_bounds {u v s t : ℝ}
    (h : (t ≤ u ∧ v ≤ s + 1) ∨ (v ≤ s ∧ t ≤ u + 1)) :
    Disjoint (circleIoo u v) (circleIcc s t) := by
  rw [disjoint_left]; rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩ ⟨y, ⟨h3, h4⟩, hyx⟩
  rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · linarith [eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) hyx.symm]
  · linarith [eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) hyx.symm]

theorem disjoint_circleIco_of_le_add_one {a b c : ℝ} (hca : c ≤ a + 1) :
    Disjoint (circleIco a b) (circleIco b c) := by
  rw [disjoint_left]; rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩ ⟨y, ⟨h3, h4⟩, hyx⟩
  linarith [eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) hyx]

theorem disjoint_circleIoc_of_le_add_one {a b c : ℝ} (hca : c ≤ a + 1) :
    Disjoint (circleIoc a b) (circleIoc b c) := by
  rw [disjoint_left]; rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩ ⟨y, ⟨h3, h4⟩, hyx⟩
  linarith [eq_of_coe_eq_of_abs_sub_lt_one (by linarith) (by linarith) hyx]
end HalfOpenCircleArcs

/-! ### Angle-doubling partition steps and wake pieces -/

section PartitionSteps
/-- Open-partition step symbol $I^\circ_\alpha$ at angle $\theta \in \mathbb{S}$: `.A` on
$((\alpha + 1) / 2, \alpha / 2 + 1)_{\mathbb{S}}$, `.B` on
$(\alpha / 2, (\alpha + 1) / 2)_{\mathbb{S}}$, and `.circ` at $\alpha / 2$ and
$(\alpha + 1) / 2$. -/
noncomputable def openStep (α : ℝ) (θ : UnitAddCircle) : OpenSymbol :=
  @ite _ (θ ∈ circleIoo ((α + 1) / 2) (α / 2 + 1)) (Classical.propDecidable _) .A
    (@ite _ (θ ∈ circleIoo (α / 2) ((α + 1) / 2)) (Classical.propDecidable _) .B .circ)

lemma openStep_def (α : ℝ) (θ : UnitAddCircle) :
    openStep α θ =
      @ite _ (θ ∈ circleIoo ((α + 1) / 2) (α / 2 + 1)) (Classical.propDecidable _) .A
        (@ite _ (θ ∈ circleIoo (α / 2) ((α + 1) / 2)) (Classical.propDecidable _) .B .circ) := by
  rfl

private lemma disjoint_openStep_arcs (α : ℝ) :
    Disjoint (circleIoo ((α + 1) / 2) (α / 2 + 1)) (circleIoo (α / 2) ((α + 1) / 2)) :=
  (disjoint_circleIco_of_le_add_one (a := α / 2) (b := (α + 1) / 2) (c := α / 2 + 1)
    le_rfl).symm.mono (circleIoo_subset_circleIco _ _) (circleIoo_subset_circleIco _ _)

@[simp, grind =] theorem openStep_eq_A_iff (α : ℝ) (θ : UnitAddCircle) :
    openStep α θ = .A ↔ θ ∈ circleIoo ((α + 1) / 2) (α / 2 + 1) := by
  by_cases hA : θ ∈ circleIoo ((α + 1) / 2) (α / 2 + 1)
  · simp [openStep_def, hA]
  · by_cases hB : θ ∈ circleIoo (α / 2) ((α + 1) / 2) <;> simp [openStep_def, hA, hB]

@[simp, grind =] theorem openStep_eq_B_iff (α : ℝ) (θ : UnitAddCircle) :
    openStep α θ = .B ↔ θ ∈ circleIoo (α / 2) ((α + 1) / 2) := by
  by_cases hA : θ ∈ circleIoo ((α + 1) / 2) (α / 2 + 1)
  · simp [openStep_def, hA, disjoint_left.mp (disjoint_openStep_arcs α) hA]
  · by_cases hB : θ ∈ circleIoo (α / 2) ((α + 1) / 2) <;> simp [openStep_def, hA, hB]

@[simp, grind =] theorem openStep_eq_circ_iff (α : ℝ) (θ : UnitAddCircle) :
    openStep α θ = .circ ↔
      θ = ((α / 2 : ℝ) : UnitAddCircle) ∨ θ = (((α + 1) / 2 : ℝ) : UnitAddCircle) := by
  obtain ⟨x, hx, rfl⟩ := exists_lift_Ico (α / 2) θ
  have hA : (x : UnitAddCircle) ∈ circleIoo ((α + 1) / 2) (α / 2 + 1) ↔
      (α + 1) / 2 < x ∧ x < α / 2 + 1 :=
    coe_mem_image_iff_of_subset_Ico (p := α / 2) (fun _ h ↦ ⟨by linarith [h.1], h.2⟩) hx
  have hB : (x : UnitAddCircle) ∈ circleIoo (α / 2) ((α + 1) / 2) ↔
      α / 2 < x ∧ x < (α + 1) / 2 :=
    coe_mem_image_iff_of_subset_Ico (p := α / 2) (fun _ h ↦ ⟨h.1.le, by linarith [h.2]⟩) hx
  have h1 : (x : UnitAddCircle) = ((α / 2 : ℝ) : UnitAddCircle) ↔ x = α / 2 :=
    ⟨UnitAddCircle.injOn_coe_Ico (α / 2) hx ⟨le_rfl, by linarith⟩, congr_arg _⟩
  have h2 : (x : UnitAddCircle) = (((α + 1) / 2 : ℝ) : UnitAddCircle) ↔ x = (α + 1) / 2 :=
    ⟨UnitAddCircle.injOn_coe_Ico (α / 2) hx ⟨by linarith, by linarith⟩, congr_arg _⟩
  rw [openStep_def, h1, h2]
  by_cases hA' : (x : UnitAddCircle) ∈ circleIoo ((α + 1) / 2) (α / 2 + 1)
  · have := hA.mp hA'; simp only [hA', ↓reduceIte, reduceCtorEq, false_iff, not_or]
    exact ⟨by linarith, by linarith⟩
  · by_cases hB' : (x : UnitAddCircle) ∈ circleIoo (α / 2) ((α + 1) / 2)
    · have := hB.mp hB'; simp only [hA', hB', ↓reduceIte, reduceCtorEq, false_iff, not_or]
      exact ⟨by linarith, by linarith⟩
    · simp only [hA', hB', ↓reduceIte, true_iff]
      rcases lt_trichotomy x ((α + 1) / 2) with hlt | heq | hgt
      · exact Or.inl (le_antisymm (not_lt.mp fun h ↦ hB' (hB.mpr ⟨h, hlt⟩)) hx.1)
      · exact Or.inr heq
      · exact absurd (hA.mpr ⟨hgt, hx.2⟩) hA'

/-- Right-continuous binary step symbol $I^+_\alpha$: `.B` on
$[\alpha / 2, (\alpha + 1) / 2)_{\mathbb{S}}$ and `.A` on
$[(\alpha + 1) / 2, \alpha / 2 + 1)_{\mathbb{S}}$. -/
noncomputable def plusStep (α : ℝ) (θ : UnitAddCircle) : BinarySymbol :=
  @ite _ (θ ∈ circleIco (α / 2) ((α + 1) / 2)) (Classical.propDecidable _) .B .A

lemma plusStep_def (α : ℝ) (θ : UnitAddCircle) :
    plusStep α θ =
      @ite _ (θ ∈ circleIco (α / 2) ((α + 1) / 2)) (Classical.propDecidable _) .B .A := by rfl

@[simp, grind =] theorem plusStep_eq_B_iff (α : ℝ) (θ : UnitAddCircle) :
    plusStep α θ = .B ↔ θ ∈ circleIco (α / 2) ((α + 1) / 2) := by
  rw [plusStep_def]; split_ifs with h <;> simp [h]

@[simp, grind =] theorem plusStep_eq_A_iff (α : ℝ) (θ : UnitAddCircle) :
    plusStep α θ = .A ↔ θ ∈ circleIco ((α + 1) / 2) (α / 2 + 1) := by
  have huniv := (circleIco_union_circleIco (a := α / 2) (b := (α + 1) / 2) (c := α / 2 + 1)
    (by linarith) (by linarith)).trans (circleIco_eq_univ_of_one_le (by linarith))
  rw [plusStep_def]; split_ifs with h
  · simp [disjoint_left.mp (disjoint_circleIco_of_le_add_one (b := (α + 1) / 2) le_rfl) h]
  · simp only [true_iff]; exact ((eq_univ_iff_forall.mp huniv) θ).resolve_left h

/-- Left-continuous binary step symbol $I^-_\alpha$: `.B` on
$(\alpha / 2, (\alpha + 1) / 2]_{\mathbb{S}}$ and `.A` on
$((\alpha + 1) / 2, \alpha / 2 + 1]_{\mathbb{S}}$. -/
noncomputable def minusStep (α : ℝ) (θ : UnitAddCircle) : BinarySymbol :=
  @ite _ (θ ∈ circleIoc (α / 2) ((α + 1) / 2)) (Classical.propDecidable _) .B .A

lemma minusStep_def (α : ℝ) (θ : UnitAddCircle) :
    minusStep α θ =
      @ite _ (θ ∈ circleIoc (α / 2) ((α + 1) / 2)) (Classical.propDecidable _) .B .A := by rfl

@[simp, grind =] theorem minusStep_eq_B_iff (α : ℝ) (θ : UnitAddCircle) :
    minusStep α θ = .B ↔ θ ∈ circleIoc (α / 2) ((α + 1) / 2) := by
  rw [minusStep_def]; split_ifs with h <;> simp [h]

@[simp, grind =] theorem minusStep_eq_A_iff (α : ℝ) (θ : UnitAddCircle) :
    minusStep α θ = .A ↔ θ ∈ circleIoc ((α + 1) / 2) (α / 2 + 1) := by
  have huniv := (circleIoc_union_circleIoc (a := α / 2) (b := (α + 1) / 2) (c := α / 2 + 1)
    (by linarith) (by linarith)).trans (circleIoc_eq_univ_of_one_le (by linarith))
  rw [minusStep_def]; split_ifs with h
  · simp [disjoint_left.mp (disjoint_circleIoc_of_le_add_one (b := (α + 1) / 2) le_rfl) h]
  · simp only [true_iff]; exact ((eq_univ_iff_forall.mp huniv) θ).resolve_left h

theorem plusStep_half (α : ℝ) : plusStep α ((α / 2 : ℝ) : UnitAddCircle) = .B :=
  (plusStep_eq_B_iff α _).mpr ⟨α / 2, ⟨le_rfl, by linarith⟩, rfl⟩

theorem plusStep_half_add_one (α : ℝ) :
    plusStep α (((α + 1) / 2 : ℝ) : UnitAddCircle) = .A :=
  (plusStep_eq_A_iff α _).mpr ⟨(α + 1) / 2, ⟨le_rfl, by linarith⟩, rfl⟩

theorem minusStep_half (α : ℝ) : minusStep α ((α / 2 : ℝ) : UnitAddCircle) = .A :=
  (minusStep_eq_A_iff α _).mpr
    ⟨α / 2 + 1, ⟨by linarith, le_rfl⟩, AddCircle.coe_add_period 1 _⟩

theorem minusStep_half_add_one (α : ℝ) :
    minusStep α (((α + 1) / 2 : ℝ) : UnitAddCircle) = .B :=
  (minusStep_eq_B_iff α _).mpr ⟨(α + 1) / 2, ⟨by linarith, le_rfl⟩, rfl⟩

theorem plusStep_eq_B_of_mem_circleIoo {α : ℝ} {θ : UnitAddCircle}
    (h : θ ∈ circleIoo (α / 2) ((α + 1) / 2)) : plusStep α θ = .B :=
  (plusStep_eq_B_iff α θ).mpr (circleIoo_subset_circleIco _ _ h)

theorem minusStep_eq_B_of_mem_circleIoo {α : ℝ} {θ : UnitAddCircle}
    (h : θ ∈ circleIoo (α / 2) ((α + 1) / 2)) : minusStep α θ = .B :=
  (minusStep_eq_B_iff α θ).mpr (circleIoo_subset_circleIoc _ _ h)

theorem plusStep_eq_A_of_mem_circleIoo {α : ℝ} {θ : UnitAddCircle}
    (h : θ ∈ circleIoo ((α + 1) / 2) (α / 2 + 1)) : plusStep α θ = .A :=
  (plusStep_eq_A_iff α θ).mpr (circleIoo_subset_circleIco _ _ h)

theorem minusStep_eq_A_of_mem_circleIoo {α : ℝ} {θ : UnitAddCircle}
    (h : θ ∈ circleIoo ((α + 1) / 2) (α / 2 + 1)) : minusStep α θ = .A :=
  (minusStep_eq_A_iff α θ).mpr (circleIoo_subset_circleIoc _ _ h)

/-- The two one-sided binary steps agree at $\theta$ iff $\theta$ is not a preimage of $\alpha$. -/
theorem plusStep_eq_minusStep_iff_openStep_ne_circ (α : ℝ) (θ : UnitAddCircle) :
    plusStep α θ = minusStep α θ ↔ openStep α θ ≠ .circ := by
  cases h : openStep α θ with
  | A =>
    have hA := (openStep_eq_A_iff α θ).mp h
    simp [plusStep_eq_A_of_mem_circleIoo hA, minusStep_eq_A_of_mem_circleIoo hA]
  | B =>
    have hB := (openStep_eq_B_iff α θ).mp h
    simp [plusStep_eq_B_of_mem_circleIoo hB, minusStep_eq_B_of_mem_circleIoo hB]
  | circ =>
    rcases (openStep_eq_circ_iff α θ).mp h with rfl | rfl <;>
      simp [plusStep_half, minusStep_half, plusStep_half_add_one, minusStep_half_add_one]

/-- Open $A$-piece $\mathbb{T}_A = ((b + 1) / 2, a / 2 + 1)_{\mathbb{S}}$ for a wake $(a, b)$. -/
noncomputable def wakePieceA (a b : ℝ) : Set UnitAddCircle := circleIoo ((b + 1) / 2) (a / 2 + 1)

lemma wakePieceA_def (a b : ℝ) : wakePieceA a b = circleIoo ((b + 1) / 2) (a / 2 + 1) := by rfl

@[simp, grind =] lemma mem_wakePieceA_iff (a b : ℝ) (θ : UnitAddCircle) :
    θ ∈ wakePieceA a b ↔ θ ∈ circleIoo ((b + 1) / 2) (a / 2 + 1) := Iff.rfl

theorem isOpen_wakePieceA (a b : ℝ) : IsOpen (wakePieceA a b) := isOpen_circleIoo _ _

/-- Open $B$-piece $\mathbb{T}_B = (b / 2, (a + 1) / 2)_{\mathbb{S}}$ for a wake $(a, b)$. -/
noncomputable def wakePieceB (a b : ℝ) : Set UnitAddCircle := circleIoo (b / 2) ((a + 1) / 2)

lemma wakePieceB_def (a b : ℝ) : wakePieceB a b = circleIoo (b / 2) ((a + 1) / 2) := by rfl

@[simp, grind =] lemma mem_wakePieceB_iff (a b : ℝ) (θ : UnitAddCircle) :
    θ ∈ wakePieceB a b ↔ θ ∈ circleIoo (b / 2) ((a + 1) / 2) := Iff.rfl

theorem isOpen_wakePieceB (a b : ℝ) : IsOpen (wakePieceB a b) := isOpen_circleIoo _ _

/-- Binary-indexed open wake piece $\mathbb{T}_c$ for $c \in \{A, B\}$. -/
noncomputable def wakePiece (a b : ℝ) : BinarySymbol → Set UnitAddCircle
  | .A => wakePieceA a b | .B => wakePieceB a b

lemma wakePiece_def (a b : ℝ) :
    wakePiece a b = fun | .A => wakePieceA a b | .B => wakePieceB a b := by rfl

@[simp, grind =] lemma wakePiece_A (a b : ℝ) : wakePiece a b .A = wakePieceA a b := by rfl

@[simp, grind =] lemma wakePiece_B (a b : ℝ) : wakePiece a b .B = wakePieceB a b := by rfl

theorem isOpen_wakePiece (a b : ℝ) (c : BinarySymbol) : IsOpen (wakePiece a b c) := by
  cases c <;> [exact isOpen_wakePieceA a b; exact isOpen_wakePieceB a b]

/-- Closed characteristic arc $\Pi_1(a, b) = [a, b]_{\mathbb{S}}$ on `UnitAddCircle`. -/
def piOne (a b : ℝ) : Set UnitAddCircle := circleIcc a b

lemma piOne_def (a b : ℝ) : piOne a b = circleIcc a b := by rfl

@[simp, grind =] lemma mem_piOne_iff (a b : ℝ) (θ : UnitAddCircle) :
    θ ∈ piOne a b ↔ θ ∈ circleIcc a b := Iff.rfl

theorem isClosed_piOne (a b : ℝ) : IsClosed (piOne a b) := isClosed_circleIcc a b

theorem isCompact_piOne (a b : ℝ) : IsCompact (piOne a b) := isCompact_circleIcc a b

/-- Preimage strip $\Pi_0(a, b) = E_2^{-1}(\Pi_1(a, b))$ on `UnitAddCircle`. -/
def piZero (a b : ℝ) : Set UnitAddCircle := circleMulMap 2 ⁻¹' piOne a b

lemma piZero_def (a b : ℝ) : piZero a b = circleMulMap 2 ⁻¹' piOne a b := by rfl

@[simp, grind =] lemma mem_piZero_iff (a b : ℝ) (θ : UnitAddCircle) :
    θ ∈ piZero a b ↔ circleMulMap 2 θ ∈ piOne a b := Iff.rfl

theorem isClosed_piZero (a b : ℝ) : IsClosed (piZero a b) :=
  (isClosed_piOne a b).preimage (continuous_circleMulMap 2)

theorem isCompact_piZero (a b : ℝ) : IsCompact (piZero a b) := (isClosed_piZero a b).isCompact

private lemma preimage_circleMulMap_two_coe_image (s : Set ℝ) :
    circleMulMap 2 ⁻¹' (((↑) : ℝ → UnitAddCircle) '' s) =
      ((↑) : ℝ → UnitAddCircle) '' ((fun y ↦ y / 2) '' s) ∪
        ((↑) : ℝ → UnitAddCircle) '' ((fun y ↦ (y + 1) / 2) '' s) := by
  ext z; simp only [mem_preimage, mem_union, mem_image]; constructor
  · rintro ⟨y, hys, hyz⟩; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [circleMulMap_coe] at hyz
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (2 * x) y).mp hyz.symm
    have hdiv : (k : ℝ) = ((k % 2 : ℤ) : ℝ) + 2 * ((k / 2 : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv k 2).symm
    rcases Int.emod_two_eq_zero_or_one k with h0 | h1
    · rw [h0, Int.cast_zero, zero_add] at hdiv
      refine Or.inl ⟨y / 2, ⟨y, hys, rfl⟩, ?_⟩
      rw [show y / 2 = x - (k / 2 : ℤ) by linarith]; exact UnitAddCircle.coe_sub_int x _
    · rw [h1, Int.cast_one] at hdiv
      refine Or.inr ⟨(y + 1) / 2, ⟨y, hys, rfl⟩, ?_⟩
      rw [show (y + 1) / 2 = x - (k / 2 : ℤ) by linarith]; exact UnitAddCircle.coe_sub_int x _
  · rintro (⟨_, ⟨y, hys, rfl⟩, rfl⟩ | ⟨_, ⟨y, hys, rfl⟩, rfl⟩)
    · exact ⟨y, hys, by rw [circleMulMap_coe, show ((2 : ℕ) : ℝ) * (y / 2) = y by ring]⟩
    · refine ⟨y, hys, ?_⟩
      rw [circleMulMap_coe, show ((2 : ℕ) : ℝ) * ((y + 1) / 2) = y + (1 : ℤ) by ring,
        UnitAddCircle.coe_add_int]

/-- Exact decomposition of $\Pi_0(a, b)$ into the two antipodal half-length closed arcs. -/
theorem piZero_eq_union (a b : ℝ) :
    piZero a b = circleIcc (a / 2) (b / 2) ∪ circleIcc ((a + 1) / 2) ((b + 1) / 2) := by
  rw [piZero_def, piOne_def, circleIcc_def, preimage_circleMulMap_two_coe_image]
  congr 1 <;> [rw [circleIcc_def]; rw [circleIcc_def]] <;> congr 1 <;>
    (ext u; simp only [mem_image, mem_Icc]; refine ⟨fun ⟨_, ⟨h1, h2⟩, hr⟩ ↦ ?_, ?_⟩)
  · subst hr; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨2 * u, ⟨by linarith, by linarith⟩, by ring⟩
  · subst hr; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨2 * u - 1, ⟨by linarith, by linarith⟩, by ring⟩

/-- `openStep α θ = .circ` iff `circleMulMap 2 θ = α` on `UnitAddCircle`. -/
theorem openStep_eq_circ_iff_circleMulMap (α : ℝ) (θ : UnitAddCircle) :
    openStep α θ = .circ ↔ circleMulMap 2 θ = (α : UnitAddCircle) := by
  have hpi : θ ∈ piZero α α ↔ circleMulMap 2 θ = (α : UnitAddCircle) := by
    simp [piZero_def, piOne_def, circleIcc_def]
  rw [openStep_eq_circ_iff, ← hpi, piZero_eq_union]; simp [circleIcc_def, or_comm]

/-- The two one-sided binary steps agree at $\theta$ iff $E_2(\theta) \ne \alpha$ on
`UnitAddCircle`. -/
theorem plusStep_eq_minusStep_iff_circleMulMap_ne (α : ℝ) (θ : UnitAddCircle) :
    plusStep α θ = minusStep α θ ↔ circleMulMap 2 θ ≠ (α : UnitAddCircle) := by
  rw [plusStep_eq_minusStep_iff_openStep_ne_circ, ne_eq, openStep_eq_circ_iff_circleMulMap]

theorem closure_wakePieceA {a b : ℝ} (hba : b - a < 1) :
    closure (wakePieceA a b) = circleIcc ((b + 1) / 2) (a / 2 + 1) :=
  closure_circleIoo_eq_circleIcc (by linarith)

theorem closure_wakePieceB {a b : ℝ} (hba : b - a < 1) :
    closure (wakePieceB a b) = circleIcc (b / 2) ((a + 1) / 2) :=
  closure_circleIoo_eq_circleIcc (by linarith)

theorem closure_wakePiece {a b : ℝ} (hba : b - a < 1) (c : BinarySymbol) :
    closure (wakePiece a b c) = match c with
      | .A => circleIcc ((b + 1) / 2) (a / 2 + 1) | .B => circleIcc (b / 2) ((a + 1) / 2) := by
  cases c <;> [exact closure_wakePieceA hba; exact closure_wakePieceB hba]

/-- Exact interior of $\Pi_0(a, b)$ whenever $b - a < 1$. -/
theorem interior_piZero_eq_union {a b : ℝ} (hba : b - a < 1) :
    interior (piZero a b) =
      circleIoo (a / 2) (b / 2) ∪ circleIoo ((a + 1) / 2) ((b + 1) / 2) := by
  have hpre : interior (piZero a b) = circleMulMap 2 ⁻¹' interior (piOne a b) :=
    Subset.antisymm (fun z hz ↦ (interior_maximal (image_subset_iff.mpr interior_subset)
      (isOpenMap_circleMulMap (by omega : 1 ≤ 2) _ isOpen_interior)) ⟨z, hz, rfl⟩)
      (interior_maximal (preimage_mono interior_subset)
        (isOpen_interior.preimage (continuous_circleMulMap 2)))
  rw [hpre, piOne_def, interior_circleIcc_eq_circleIoo hba, circleIoo_def,
    preimage_circleMulMap_two_coe_image]
  congr 1 <;> [rw [circleIoo_def]; rw [circleIoo_def]] <;> congr 1 <;>
    (ext u; simp only [mem_image, mem_Ioo]; refine ⟨fun ⟨_, ⟨h1, h2⟩, hr⟩ ↦ ?_, ?_⟩)
  · subst hr; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨2 * u, ⟨by linarith, by linarith⟩, by ring⟩
  · subst hr; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨2 * u - 1, ⟨by linarith, by linarith⟩, by ring⟩

theorem disjoint_wakePieceA_wakePieceB {a b : ℝ} (hab : a ≤ b) :
    Disjoint (wakePieceA a b) (wakePieceB a b) :=
  (disjoint_circleIoo_circleIcc_of_bounds (Or.inl ⟨by linarith, by linarith⟩)).mono_right
    (circleIoo_subset_circleIcc _ _)

theorem disjoint_wakePieceA_piZero (a b : ℝ) : Disjoint (wakePieceA a b) (piZero a b) := by
  rw [piZero_eq_union, disjoint_union_right]
  exact ⟨disjoint_circleIoo_circleIcc_of_bounds (Or.inl ⟨by linarith, by linarith⟩),
    disjoint_circleIoo_circleIcc_of_bounds (Or.inl ⟨le_rfl, by linarith⟩)⟩

theorem disjoint_wakePieceB_piZero (a b : ℝ) : Disjoint (wakePieceB a b) (piZero a b) := by
  rw [piZero_eq_union, disjoint_union_right]
  exact ⟨disjoint_circleIoo_circleIcc_of_bounds (Or.inl ⟨le_rfl, by linarith⟩),
    disjoint_circleIoo_circleIcc_of_bounds (Or.inr ⟨le_rfl, by linarith⟩)⟩

/-- Partition covering: `wakePieceA a b ∪ wakePieceB a b ∪ piZero a b = Set.univ`. -/
theorem wakePieceA_union_wakePieceB_union_piZero (a b : ℝ) :
    wakePieceA a b ∪ wakePieceB a b ∪ piZero a b = Set.univ := by
  refine eq_univ_iff_forall.mpr fun z ↦ ?_
  obtain ⟨x, hx, rfl⟩ := exists_lift_Ico (a / 2) z; rw [piZero_eq_union]
  by_cases h1 : x ≤ b / 2
  · exact Or.inr (Or.inl ⟨x, ⟨hx.1, h1⟩, rfl⟩)
  · by_cases h2 : x < (a + 1) / 2
    · exact Or.inl (Or.inr ⟨x, ⟨lt_of_not_ge h1, h2⟩, rfl⟩)
    · by_cases h3 : x ≤ (b + 1) / 2
      · exact Or.inr (Or.inr ⟨x, ⟨le_of_not_gt h2, h3⟩, rfl⟩)
      · exact Or.inl (Or.inl ⟨x, ⟨lt_of_not_ge h3, hx.2⟩, rfl⟩)

/-- Three-symbol wake step map $I_{(a, b)}$ taking values in `WakeSymbol`. -/
noncomputable def wakeStep (a b : ℝ) (θ : UnitAddCircle) : WakeSymbol :=
  @ite _ (θ ∈ wakePieceA a b) (Classical.propDecidable _) .A
    (@ite _ (θ ∈ wakePieceB a b) (Classical.propDecidable _) .B .star)

lemma wakeStep_def (a b : ℝ) (θ : UnitAddCircle) :
    wakeStep a b θ = @ite _ (θ ∈ wakePieceA a b) (Classical.propDecidable _) .A
      (@ite _ (θ ∈ wakePieceB a b) (Classical.propDecidable _) .B .star) := by rfl

@[simp, grind =] theorem wakeStep_eq_A_iff (a b : ℝ) (θ : UnitAddCircle) :
    wakeStep a b θ = .A ↔ θ ∈ wakePieceA a b := by
  by_cases hA : θ ∈ wakePieceA a b
  · simp [wakeStep_def, hA]
  · by_cases hB : θ ∈ wakePieceB a b <;> simp [wakeStep_def, hA, hB]

theorem wakeStep_eq_B_iff {a b : ℝ} (hab : a ≤ b) (θ : UnitAddCircle) :
    wakeStep a b θ = .B ↔ θ ∈ wakePieceB a b := by
  by_cases hA : θ ∈ wakePieceA a b
  · simp [wakeStep_def, hA, disjoint_left.mp (disjoint_wakePieceA_wakePieceB hab) hA]
  · by_cases hB : θ ∈ wakePieceB a b <;> simp [wakeStep_def, hA, hB]

theorem wakeStep_eq_star_iff (a b : ℝ) (θ : UnitAddCircle) :
    wakeStep a b θ = .star ↔ θ ∈ piZero a b := by
  by_cases hA : θ ∈ wakePieceA a b
  · simp [wakeStep_def, hA, disjoint_left.mp (disjoint_wakePieceA_piZero a b) hA]
  · by_cases hB : θ ∈ wakePieceB a b
    · simp [wakeStep_def, hA, hB, disjoint_left.mp (disjoint_wakePieceB_piZero a b) hB]
    · simp only [wakeStep_def, hA, hB, ↓reduceIte, true_iff]
      rcases eq_univ_iff_forall.mp (wakePieceA_union_wakePieceB_union_piZero a b) θ with
        (h | h) | h
      exacts [absurd h hA, absurd h hB, h]

/-- `wakeStep a b θ = c.toWake` iff $\theta \in \mathbb{T}_c$ whenever $a \le b$. -/
theorem wakeStep_eq_toWake_iff {a b : ℝ} (hab : a ≤ b) (c : BinarySymbol) (θ : UnitAddCircle) :
    wakeStep a b θ = c.toWake ↔ θ ∈ wakePiece a b c := by
  cases c
  · exact wakeStep_eq_A_iff a b θ
  · exact wakeStep_eq_B_iff hab θ

/-- Whenever `wakeStep a b θ = c.toWake` ($a \le b$), both one-sided step symbols
`plusStep a θ` and `minusStep b θ` equal `c`. -/
theorem plusStep_eq_of_wakeStep_eq {a b : ℝ} (hab : a ≤ b)
    {θ : UnitAddCircle} {c : BinarySymbol} (h : wakeStep a b θ = c.toWake) :
    plusStep a θ = c ∧ minusStep b θ = c := by
  cases c with
  | A =>
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := (wakeStep_eq_A_iff a b θ).mp h
    exact ⟨(plusStep_eq_A_iff a _).mpr ⟨x, ⟨by linarith, hx2⟩, rfl⟩,
      (minusStep_eq_A_iff b _).mpr ⟨x, ⟨hx1, by linarith⟩, rfl⟩⟩
  | B =>
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := (wakeStep_eq_B_iff hab θ).mp h
    exact ⟨(plusStep_eq_B_iff a _).mpr ⟨x, ⟨by linarith, hx2⟩, rfl⟩,
      (minusStep_eq_B_iff b _).mpr ⟨x, ⟨hx1, by linarith⟩, rfl⟩⟩

/-- The open partitions at $a$ and $b$ ($a < b$, $b - a < 1$) differ at $\theta$ iff
$\theta \in \Pi_0(a, b)$. -/
theorem openStep_ne_iff_mem_piZero {a b : ℝ} (hab : a < b) (hba : b - a < 1)
    (θ : UnitAddCircle) : openStep b θ ≠ openStep a θ ↔ θ ∈ piZero a b := by
  refine ⟨fun hne ↦ ?_, fun hpi ↦ ?_⟩
  · by_contra hnot
    rcases eq_univ_iff_forall.mp (wakePieceA_union_wakePieceB_union_piZero a b) θ with
      (⟨x, ⟨hx1, hx2⟩, rfl⟩ | ⟨x, ⟨hx1, hx2⟩, rfl⟩) | hpi
    · rw [(openStep_eq_A_iff b _).mpr ⟨x, ⟨hx1, by linarith⟩, rfl⟩,
        (openStep_eq_A_iff a _).mpr ⟨x, ⟨by linarith, hx2⟩, rfl⟩] at hne; exact hne rfl
    · rw [(openStep_eq_B_iff b _).mpr ⟨x, ⟨hx1, by linarith⟩, rfl⟩,
        (openStep_eq_B_iff a _).mpr ⟨x, ⟨by linarith, hx2⟩, rfl⟩] at hne; exact hne rfl
    · exact hnot hpi
  · rw [piZero_eq_union] at hpi
    rcases hpi with ⟨x, ⟨hx1, hx2⟩, rfl⟩ | ⟨x, ⟨hx1, hx2⟩, rfl⟩
    · rcases eq_or_lt_of_le hx2 with rfl | hlt
      · rw [(openStep_eq_circ_iff b _).mpr (Or.inl rfl),
          (openStep_eq_B_iff a _).mpr ⟨b / 2, ⟨by linarith, by linarith⟩, rfl⟩]; decide
      · rw [(openStep_eq_A_iff b _).mpr
          ⟨x + 1, ⟨by linarith, by linarith⟩, AddCircle.coe_add_period 1 x⟩]
        exact fun heq ↦ disjoint_left.mp
          (disjoint_circleIoo_circleIcc_of_bounds (Or.inl ⟨by linarith, by linarith⟩))
          ((openStep_eq_A_iff a _).mp heq.symm) ⟨x, ⟨hx1, hx2⟩, rfl⟩
    · rcases eq_or_lt_of_le hx2 with rfl | hlt
      · rw [(openStep_eq_circ_iff b _).mpr (Or.inr rfl),
          (openStep_eq_A_iff a _).mpr ⟨(b + 1) / 2, ⟨by linarith, by linarith⟩, rfl⟩]
        decide
      · rw [(openStep_eq_B_iff b _).mpr ⟨x, ⟨by linarith, hlt⟩, rfl⟩]
        exact fun heq ↦ disjoint_left.mp
          (disjoint_circleIoo_circleIcc_of_bounds (Or.inr ⟨le_rfl, by linarith⟩))
          ((openStep_eq_B_iff a _).mp heq.symm) ⟨x, ⟨hx1, hx2⟩, rfl⟩

/-- The one-sided steps `plusStep a` and `minusStep b` disagree at $\theta$ iff
$\theta \in \Pi_0(a, b)$ (for $a \le b$ and $b - a < 1$). -/
theorem plusStep_ne_minusStep_iff_mem_piZero {a b : ℝ} (hab : a ≤ b) (hba : b - a < 1)
    (θ : UnitAddCircle) : plusStep a θ ≠ minusStep b θ ↔ θ ∈ piZero a b := by
  refine ⟨fun hne ↦ ?_, fun hpi ↦ ?_⟩
  · by_contra hnot
    rcases eq_univ_iff_forall.mp (wakePieceA_union_wakePieceB_union_piZero a b) θ with
      (hA | hB) | hpi
    · have h := plusStep_eq_of_wakeStep_eq hab (c := .A) ((wakeStep_eq_A_iff a b θ).mpr hA)
      exact hne (h.1.trans h.2.symm)
    · have h := plusStep_eq_of_wakeStep_eq hab (c := .B) ((wakeStep_eq_B_iff hab θ).mpr hB)
      exact hne (h.1.trans h.2.symm)
    · exact hnot hpi
  · rw [piZero_eq_union] at hpi
    rcases hpi with ⟨x, ⟨hx1, hx2⟩, rfl⟩ | ⟨x, ⟨hx1, hx2⟩, rfl⟩
    · rw [(plusStep_eq_B_iff a _).mpr ⟨x, ⟨hx1, by linarith⟩, rfl⟩,
        (minusStep_eq_A_iff b _).mpr
          ⟨x + 1, ⟨by linarith, by linarith⟩, AddCircle.coe_add_period 1 x⟩]; decide
    · rw [(plusStep_eq_A_iff a _).mpr ⟨x, ⟨hx1, by linarith⟩, rfl⟩,
        (minusStep_eq_B_iff b _).mpr ⟨x, ⟨by linarith, hx2⟩, rfl⟩]; decide

/-- The opposite one-sided steps `minusStep a` and `plusStep b` agree at $\theta$ iff
$\theta \notin \mathrm{int}(\Pi_0(a, b))$ (for $a < b$ and $b - a < 1$). -/
theorem minusStep_eq_plusStep_iff_notMem_interior_piZero {a b : ℝ} (hab : a < b)
    (hba : b - a < 1) (θ : UnitAddCircle) :
    minusStep a θ = plusStep b θ ↔ θ ∉ interior (piZero a b) := by
  refine ⟨fun heq hint ↦ ?_, fun hnot ↦ ?_⟩
  · rw [interior_piZero_eq_union hba] at hint
    rcases hint with ⟨x, ⟨hx1, hx2⟩, rfl⟩ | ⟨x, ⟨hx1, hx2⟩, rfl⟩
    · rw [(minusStep_eq_B_iff a _).mpr ⟨x, ⟨hx1, by linarith⟩, rfl⟩,
        (plusStep_eq_A_iff b _).mpr
          ⟨x + 1, ⟨by linarith, by linarith⟩, AddCircle.coe_add_period 1 x⟩] at heq
      exact absurd heq (by decide)
    · rw [(minusStep_eq_A_iff a _).mpr ⟨x, ⟨hx1, by linarith⟩, rfl⟩,
        (plusStep_eq_B_iff b _).mpr ⟨x, ⟨by linarith, hx2⟩, rfl⟩] at heq
      exact absurd heq (by decide)
  · obtain ⟨x, hx, rfl⟩ := exists_lift_Ico (a / 2) θ
    rw [interior_piZero_eq_union hba] at hnot
    by_cases h1 : x < b / 2
    · have hxa : x = a / 2 :=
        le_antisymm (not_lt.mp fun h ↦ hnot (Or.inl ⟨x, ⟨h, h1⟩, rfl⟩)) hx.1
      rw [hxa, minusStep_half a, (plusStep_eq_A_iff b _).mpr
        ⟨a / 2 + 1, ⟨by linarith, by linarith⟩, AddCircle.coe_add_period 1 _⟩]
    · by_cases h2 : x ≤ (a + 1) / 2
      · rw [(minusStep_eq_B_iff a _).mpr ⟨x, ⟨by linarith, h2⟩, rfl⟩,
          (plusStep_eq_B_iff b _).mpr ⟨x, ⟨le_of_not_gt h1, by linarith⟩, rfl⟩]
      · have h3 : (b + 1) / 2 ≤ x :=
          not_lt.mp fun hlt ↦ hnot (Or.inr ⟨x, ⟨lt_of_not_ge h2, hlt⟩, rfl⟩)
        rw [(minusStep_eq_A_iff a _).mpr ⟨x, ⟨lt_of_not_ge h2, hx.2.le⟩, rfl⟩,
          (plusStep_eq_A_iff b _).mpr ⟨x, ⟨h3, by linarith [hx.2]⟩, rfl⟩]
end PartitionSteps

/-! ### Infinite symbolic codings, cylinder sets, and discontinuity locus -/

section SymbolicCodings
/-- Infinite open-partition coding $I^\circ_\alpha(\theta) \in \{A, B, \circ\}^{\mathbb{N}}$. -/
noncomputable def angleCodingCirc (α : ℝ) (θ : UnitAddCircle) (n : ℕ) : OpenSymbol :=
  openStep α ((circleMulMap 2)^[n] θ)

lemma angleCodingCirc_def (α : ℝ) (θ : UnitAddCircle) :
    angleCodingCirc α θ = fun n ↦ openStep α ((circleMulMap 2)^[n] θ) := by rfl

@[simp, grind =] lemma angleCodingCirc_apply (α : ℝ) (θ : UnitAddCircle) (n : ℕ) :
    angleCodingCirc α θ n = openStep α ((circleMulMap 2)^[n] θ) := by rfl

theorem angleCodingCirc_circleMulMap (α : ℝ) (θ : UnitAddCircle) (n : ℕ) :
    angleCodingCirc α (circleMulMap 2 θ) n = angleCodingCirc α θ (n + 1) :=
  congrArg (openStep α) (Function.iterate_succ_apply (circleMulMap 2) n θ).symm

/-- Infinite right-continuous binary coding $I^+_\alpha(\theta) \in \{A, B\}^{\mathbb{N}}$. -/
noncomputable def angleCodingPlus (α : ℝ) (θ : UnitAddCircle) (n : ℕ) : BinarySymbol :=
  plusStep α ((circleMulMap 2)^[n] θ)

lemma angleCodingPlus_def (α : ℝ) (θ : UnitAddCircle) :
    angleCodingPlus α θ = fun n ↦ plusStep α ((circleMulMap 2)^[n] θ) := by rfl

@[simp, grind =] lemma angleCodingPlus_apply (α : ℝ) (θ : UnitAddCircle) (n : ℕ) :
    angleCodingPlus α θ n = plusStep α ((circleMulMap 2)^[n] θ) := by rfl

theorem angleCodingPlus_circleMulMap (α : ℝ) (θ : UnitAddCircle) (n : ℕ) :
    angleCodingPlus α (circleMulMap 2 θ) n = angleCodingPlus α θ (n + 1) :=
  congrArg (plusStep α) (Function.iterate_succ_apply (circleMulMap 2) n θ).symm

/-- Infinite left-continuous binary coding $I^-_\alpha(\theta) \in \{A, B\}^{\mathbb{N}}$. -/
noncomputable def angleCodingMinus (α : ℝ) (θ : UnitAddCircle) (n : ℕ) : BinarySymbol :=
  minusStep α ((circleMulMap 2)^[n] θ)

lemma angleCodingMinus_def (α : ℝ) (θ : UnitAddCircle) :
    angleCodingMinus α θ = fun n ↦ minusStep α ((circleMulMap 2)^[n] θ) := by rfl

@[simp, grind =] lemma angleCodingMinus_apply (α : ℝ) (θ : UnitAddCircle) (n : ℕ) :
    angleCodingMinus α θ n = minusStep α ((circleMulMap 2)^[n] θ) := by rfl

theorem angleCodingMinus_circleMulMap (α : ℝ) (θ : UnitAddCircle) (n : ℕ) :
    angleCodingMinus α (circleMulMap 2 θ) n = angleCodingMinus α θ (n + 1) :=
  congrArg (minusStep α) (Function.iterate_succ_apply (circleMulMap 2) n θ).symm

/-- Infinite three-symbol wake coding $I_{(a, b)}(\theta) \in \{A, B, \star\}^{\mathbb{N}}$. -/
noncomputable def wakeCoding (a b : ℝ) (θ : UnitAddCircle) (n : ℕ) : WakeSymbol :=
  wakeStep a b ((circleMulMap 2)^[n] θ)

lemma wakeCoding_def (a b : ℝ) (θ : UnitAddCircle) :
    wakeCoding a b θ = fun n ↦ wakeStep a b ((circleMulMap 2)^[n] θ) := by rfl

@[simp, grind =] lemma wakeCoding_apply (a b : ℝ) (θ : UnitAddCircle) (n : ℕ) :
    wakeCoding a b θ n = wakeStep a b ((circleMulMap 2)^[n] θ) := by rfl

theorem wakeCoding_circleMulMap (a b : ℝ) (θ : UnitAddCircle) (n : ℕ) :
    wakeCoding a b (circleMulMap 2 θ) n = wakeCoding a b θ (n + 1) :=
  congrArg (wakeStep a b) (Function.iterate_succ_apply (circleMulMap 2) n θ).symm

/-- Cylinder set $\mathbb{T}_w = \{\theta \in \mathbb{S} \mid I_{(a, b)}(\theta)|_{|w|} = w\}$
for a finite word `w : List WakeSymbol`. -/
def cylinderSet (a b : ℝ) (w : List WakeSymbol) : Set UnitAddCircle :=
  {θ | ∀ i : Fin w.length, wakeCoding a b θ i = w[i]}

lemma cylinderSet_def (a b : ℝ) (w : List WakeSymbol) :
    cylinderSet a b w = {θ | ∀ i : Fin w.length, wakeCoding a b θ i = w[i]} := by rfl

@[grind =] lemma mem_cylinderSet_iff (a b : ℝ) (w : List WakeSymbol) (θ : UnitAddCircle) :
    θ ∈ cylinderSet a b w ↔ ∀ i : Fin w.length, wakeCoding a b θ i = w[i] := Iff.rfl

@[simp] theorem cylinderSet_nil (a b : ℝ) : cylinderSet a b [] = Set.univ := by
  ext θ; simp [mem_cylinderSet_iff]

theorem cylinderSet_cons (a b : ℝ) (s : WakeSymbol) (w : List WakeSymbol) :
    cylinderSet a b (s :: w) =
      {θ | wakeStep a b θ = s} ∩ circleMulMap 2 ⁻¹' cylinderSet a b w := by
  ext θ; simp only [mem_cylinderSet_iff, mem_inter_iff, mem_ofPred_eq, mem_preimage]
  refine ⟨fun h ↦ ⟨by simpa using h ⟨0, Nat.succ_pos _⟩, fun i ↦ by
      simpa [wakeCoding_circleMulMap] using h i.succ⟩, fun ⟨h0, htl⟩ i ↦ ?_⟩
  cases i using Fin.cases with
  | zero => simpa using h0
  | succ j => simpa [wakeCoding_circleMulMap] using htl j

theorem cylinderSet_append (a b : ℝ) (u v : List WakeSymbol) :
    cylinderSet a b (u ++ v) =
      cylinderSet a b u ∩ (circleMulMap 2)^[u.length] ⁻¹' cylinderSet a b v := by
  induction u with
  | nil => simp
  | cons s u ih =>
    rw [List.cons_append, cylinderSet_cons, cylinderSet_cons, ih, preimage_inter,
      List.length_cons, Function.iterate_succ, preimage_comp, inter_assoc]

theorem cylinderSet_singleton_A (a b : ℝ) : cylinderSet a b [.A] = wakePieceA a b := by
  rw [cylinderSet_cons, cylinderSet_nil, preimage_univ, inter_univ]; ext θ; simp

theorem cylinderSet_singleton_B {a b : ℝ} (hab : a ≤ b) :
    cylinderSet a b [.B] = wakePieceB a b := by
  ext θ; rw [cylinderSet_cons, cylinderSet_nil, preimage_univ, inter_univ]
  simp [wakeStep_eq_B_iff hab]

theorem cylinderSet_singleton_star (a b : ℝ) : cylinderSet a b [.star] = piZero a b := by
  ext θ; rw [cylinderSet_cons, cylinderSet_nil, preimage_univ, inter_univ]
  simp [wakeStep_eq_star_iff]

/-- Discontinuity locus $\mathrm{Disc}(a, b) = \{\theta \in \mathbb{S} \mid
I^\circ_b(\theta) \ne I^\circ_a(\theta)\}$. -/
def discLocus (a b : ℝ) : Set UnitAddCircle :=
  {θ | angleCodingCirc b θ ≠ angleCodingCirc a θ}

lemma discLocus_def (a b : ℝ) :
    discLocus a b = {θ | angleCodingCirc b θ ≠ angleCodingCirc a θ} := by rfl

@[simp, grind =] lemma mem_discLocus_iff (a b : ℝ) (θ : UnitAddCircle) :
    θ ∈ discLocus a b ↔ angleCodingCirc b θ ≠ angleCodingCirc a θ := Iff.rfl

/-- Iterated preimage boundary $\Xi(a, b) = \bigcup_{n \ge 1} E_2^{-n}(\{a, b\})$. -/
def preimageBoundary (a b : ℝ) : Set UnitAddCircle :=
  ⋃ n ≥ 1, (circleMulMap 2)^[n] ⁻¹' {(a : UnitAddCircle), (b : UnitAddCircle)}

lemma preimageBoundary_def (a b : ℝ) :
    preimageBoundary a b =
      ⋃ n ≥ 1, (circleMulMap 2)^[n] ⁻¹' {(a : UnitAddCircle), (b : UnitAddCircle)} := by rfl

@[grind =] lemma mem_preimageBoundary_iff (a b : ℝ) (θ : UnitAddCircle) :
    θ ∈ preimageBoundary a b ↔
      ∃ n ≥ 1, (circleMulMap 2)^[n] θ = (a : UnitAddCircle) ∨
        (circleMulMap 2)^[n] θ = (b : UnitAddCircle) := by simp [preimageBoundary_def]

/-- Characterization of the discontinuity locus: $\mathrm{Disc}(a, b) = \bigcup_{m \ge 1}
E_2^{-m}(\Pi_1(a, b))$ for $a < b$ with $b - a < 1$. -/
theorem discLocus_eq_iUnion_preimage_piOne {a b : ℝ} (hab : a < b) (hba : b - a < 1) :
    discLocus a b = ⋃ m ≥ 1, (circleMulMap 2)^[m] ⁻¹' piOne a b := by
  ext θ
  simp only [mem_discLocus_iff, ne_eq, funext_iff, not_forall, angleCodingCirc_apply,
    openStep_ne_iff_mem_piZero hab hba, mem_piZero_iff, mem_iUnion, mem_preimage]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, Nat.succ_pos k, by rwa [Function.iterate_succ_apply']⟩,
    fun ⟨m, hm, hmem⟩ ↦ ⟨m - 1, by
      rwa [← Function.iterate_succ_apply' (circleMulMap 2), Nat.succ_eq_add_one,
        Nat.sub_add_cancel hm]⟩⟩

/-- $\theta \in \mathrm{Disc}(a, b)$ iff its wake itinerary `wakeCoding a b θ` contains `.star`. -/
theorem mem_discLocus_iff_exists_wakeCoding_star {a b : ℝ} (hab : a < b) (hba : b - a < 1)
    (θ : UnitAddCircle) : θ ∈ discLocus a b ↔ ∃ n : ℕ, wakeCoding a b θ n = .star := by
  simp only [mem_discLocus_iff, ne_eq, funext_iff, not_forall, angleCodingCirc_apply,
    openStep_ne_iff_mem_piZero hab hba, wakeCoding_apply, wakeStep_eq_star_iff]

/-- $\theta \in \mathrm{Disc}(a, b)$ iff the one-sided binary itineraries $I^+_a(\theta)$ and
$I^-_b(\theta)$ differ. -/
theorem mem_discLocus_iff_angleCodingPlus_ne_angleCodingMinus {a b : ℝ} (hab : a < b)
    (hba : b - a < 1) (θ : UnitAddCircle) :
    θ ∈ discLocus a b ↔ angleCodingPlus a θ ≠ angleCodingMinus b θ := by
  simp only [mem_discLocus_iff, ne_eq, funext_iff, not_forall, angleCodingCirc_apply,
    angleCodingPlus_apply, angleCodingMinus_apply, openStep_ne_iff_mem_piZero hab hba,
    plusStep_ne_minusStep_iff_mem_piZero hab.le hba]
end SymbolicCodings

/-! ### Exact floor/ceiling kneading formulas and parity theorem -/

section KneadingParity
private lemma coe_mem_circleIco_half_iff_even_floor (α y : ℝ) :
    (y : UnitAddCircle) ∈ circleIco (α / 2) ((α + 1) / 2) ↔ Even ⌊2 * y - α⌋ := by
  rw [mem_circleIco_iff]; constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, hxy⟩
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub y x).mp hxy.symm
    have : ⌊2 * y - α⌋ = 2 * k :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := Int.floor_eq_iff.mp (by omega : ⌊2 * y - α⌋ = 2 * k)
    push_cast at h1 h2
    exact ⟨y - k, ⟨by linarith, by linarith⟩, UnitAddCircle.coe_sub_int y k⟩

private lemma coe_mem_circleIoc_half_iff_even_ceil_sub_one (α y : ℝ) :
    (y : UnitAddCircle) ∈ circleIoc (α / 2) ((α + 1) / 2) ↔ Even (⌈2 * y - α⌉ - 1) := by
  rw [mem_circleIoc_iff]; constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, hxy⟩
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub y x).mp hxy.symm
    have : ⌈2 * y - α⌉ = 2 * k + 1 :=
      Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    obtain ⟨h1, h2⟩ := Int.ceil_eq_iff.mp (by omega : ⌈2 * y - α⌉ = 2 * k + 1)
    push_cast at h1 h2
    exact ⟨y - k, ⟨by linarith, by linarith⟩, UnitAddCircle.coe_sub_int y k⟩

private lemma iterate_circleMulMap_two_coe (n : ℕ) (θ : ℝ) :
    (circleMulMap 2)^[n] (θ : UnitAddCircle) = (((2 : ℝ) ^ n * θ : ℝ) : UnitAddCircle) := by
  rw [circleMulMap_iterate, circleMulMap_coe]; push_cast; rfl

/-- Exact floor parity formula for `angleCodingPlus` at step $m - 1$ ($m \ge 1$). -/
theorem angleCodingPlus_apply_eq_B_iff (α θ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    angleCodingPlus α (θ : UnitAddCircle) (m - 1) = .B ↔
      Even ⌊(2 : ℝ) ^ m * θ - α⌋ := by
  rw [angleCodingPlus_apply, iterate_circleMulMap_two_coe, plusStep_eq_B_iff,
    coe_mem_circleIco_half_iff_even_floor, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]

/-- Exact ceiling parity formula for `angleCodingMinus` at step $m - 1$ ($m \ge 1$). -/
theorem angleCodingMinus_apply_eq_B_iff (α θ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    angleCodingMinus α (θ : UnitAddCircle) (m - 1) = .B ↔
      Even (⌈(2 : ℝ) ^ m * θ - α⌉ - 1) := by
  rw [angleCodingMinus_apply, iterate_circleMulMap_two_coe, minusStep_eq_B_iff,
    coe_mem_circleIoc_half_iff_even_ceil_sub_one, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hm]

/-- Exact floor parity formula for $I^+_\alpha(\alpha)$ at step $m - 1$ ($m \ge 1$). -/
theorem angleCodingPlus_self_eq_B_iff (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    angleCodingPlus α (α : UnitAddCircle) (m - 1) = .B ↔
      Even ⌊((2 : ℝ) ^ m - 1) * α⌋ := by
  rw [angleCodingPlus_apply_eq_B_iff α α hm, sub_mul, one_mul]

/-- Exact ceiling parity formula for $I^-_\alpha(\alpha)$ at step $m - 1$ ($m \ge 1$). -/
theorem angleCodingMinus_self_eq_B_iff (α : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    angleCodingMinus α (α : UnitAddCircle) (m - 1) = .B ↔
      Even (⌈((2 : ℝ) ^ m - 1) * α⌉ - 1) := by
  rw [angleCodingMinus_apply_eq_B_iff α α hm, sub_mul, one_mul]

/-- An integer $j$ lies in `Finset.Ioo ⌊x⌋ ⌈y⌉` iff $x < j < y$ in $\mathbb{R}$. -/
theorem mem_Ioo_floor_ceil_iff (x y : ℝ) (j : ℤ) :
    j ∈ Finset.Ioo ⌊x⌋ ⌈y⌉ ↔ x < (j : ℝ) ∧ (j : ℝ) < y := by
  rw [Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil]

/-- Parity theorem for kneading sequences: for $a < b$ and $m \ge 1$, the $(m - 1)$-th symbols of
$I^+_a(a)$ and $I^-_b(b)$ agree iff the number of integers strictly between $(2^m - 1) a$ and
$(2^m - 1) b$ is even. -/
theorem angleCodingPlus_eq_angleCodingMinus_iff_even_card_Ioo {a b : ℝ} (hab : a < b)
    {m : ℕ} (hm : 1 ≤ m) :
    angleCodingPlus a (a : UnitAddCircle) (m - 1) =
        angleCodingMinus b (b : UnitAddCircle) (m - 1) ↔
      Even (Finset.Ioo ⌊((2 : ℝ) ^ m - 1) * a⌋ ⌈((2 : ℝ) ^ m - 1) * b⌉).card := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
    linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : m ≠ 0)]
  set x : ℝ := ((2 : ℝ) ^ m - 1) * a; set y : ℝ := ((2 : ℝ) ^ m - 1) * b
  have hlt : ⌊x⌋ < ⌈y⌉ := by
    exact_mod_cast ((Int.floor_le x).trans_lt ((mul_lt_mul_of_pos_left hab hpow).trans_le
      (Int.le_ceil y)))
  have hcard : ((Finset.Ioo ⌊x⌋ ⌈y⌉).card : ℤ) = (⌈y⌉ - 1) - ⌊x⌋ := by
    rw [Int.card_Ioo_of_lt ⌊x⌋ ⌈y⌉ hlt]; ring
  rw [← Int.even_natCast, hcard, Int.even_sub, ← angleCodingPlus_self_eq_B_iff a hm,
    ← angleCodingMinus_self_eq_B_iff b hm]
  cases angleCodingPlus a (a : UnitAddCircle) (m - 1) <;>
    cases angleCodingMinus b (b : UnitAddCircle) (m - 1) <;> simp

/-- An integer $j$ lies in `Finset.Ioc ⌊x⌋ ⌊y⌋` iff $x < j \le y$ in $\mathbb{R}$. -/
theorem mem_Ioc_floor_floor_iff (x y : ℝ) (j : ℤ) :
    j ∈ Finset.Ioc ⌊x⌋ ⌊y⌋ ↔ x < (j : ℝ) ∧ (j : ℝ) ≤ y := by
  rw [Finset.mem_Ioc, Int.floor_lt, Int.le_floor]

/-- Same-side parity theorem for kneading sequences: for $a \le b$ and $m \ge 1$, the $(m - 1)$-th
symbols of $I^+_a(a)$ and $I^+_b(b)$ agree iff the number of integers in
$((2^m - 1) a, (2^m - 1) b]$ is even. -/
theorem angleCodingPlus_eq_angleCodingPlus_iff_even_card_Ioc {a b : ℝ} (hab : a ≤ b)
    {m : ℕ} (hm : 1 ≤ m) :
    angleCodingPlus a (a : UnitAddCircle) (m - 1) =
        angleCodingPlus b (b : UnitAddCircle) (m - 1) ↔
      Even (Finset.Ioc ⌊((2 : ℝ) ^ m - 1) * a⌋ ⌊((2 : ℝ) ^ m - 1) * b⌋).card := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
    linarith [one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega : m ≠ 0)]
  set x : ℝ := ((2 : ℝ) ^ m - 1) * a; set y : ℝ := ((2 : ℝ) ^ m - 1) * b
  have hle : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono (mul_le_mul_of_nonneg_left hab hpow.le)
  have hcard : ((Finset.Ioc ⌊x⌋ ⌊y⌋).card : ℤ) = ⌊y⌋ - ⌊x⌋ := by
    rw [Int.card_Ioc]; omega
  rw [← Int.even_natCast, hcard, Int.even_sub, ← angleCodingPlus_self_eq_B_iff a hm,
    ← angleCodingPlus_self_eq_B_iff b hm]
  cases angleCodingPlus a (a : UnitAddCircle) (m - 1) <;>
    cases angleCodingPlus b (b : UnitAddCircle) (m - 1) <;> simp
end KneadingParity

/-! ### Branch homeomorphisms of `circleMulMap 2` on closures of wake pieces -/

section BranchHomeomorphisms
private lemma injOn_circleMulMap_two_circleIcc {p q : ℝ} (hlen : q - p < 1 / 2) :
    InjOn (circleMulMap 2) (circleIcc p q) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hfg; rw [circleMulMap_coe, circleMulMap_coe] at hfg
  have h2 := eq_of_coe_eq_of_abs_sub_lt_one (by push_cast; linarith [hx.1, hy.2])
    (by push_cast; linarith [hx.2, hy.1]) hfg
  exact congr_arg _ (by push_cast at h2; linarith)

/-- `circleMulMap 2` is injective on `closure (wakePiece a b c)` ($a < b$, $b - a < 1$). -/
theorem injOn_circleMulMap_closure_wakePiece {a b : ℝ} (hab : a < b) (hba : b - a < 1)
    (c : BinarySymbol) : InjOn (circleMulMap 2) (closure (wakePiece a b c)) := by
  rw [closure_wakePiece hba c]; cases c <;> exact injOn_circleMulMap_two_circleIcc (by linarith)

/-- `circleMulMap 2` maps `closure (wakePiece a b c)` onto `circleIcc b (a + 1)` ($b - a < 1$). -/
theorem image_circleMulMap_closure_wakePiece {a b : ℝ} (hba : b - a < 1) (c : BinarySymbol) :
    circleMulMap 2 '' closure (wakePiece a b c) = circleIcc b (a + 1) := by
  rw [closure_wakePiece hba c]
  cases c <;> rw [image_circleMulMap_circleIcc (by omega : 1 ≤ 2)]
  · rw [show ((2 : ℕ) : ℝ) * ((b + 1) / 2) = b + (1 : ℤ) by push_cast; ring,
      show ((2 : ℕ) : ℝ) * (a / 2 + 1) = (a + 1) + (1 : ℤ) by push_cast; ring,
      circleIcc_add_int]
  · rw [show ((2 : ℕ) : ℝ) * (b / 2) = b by push_cast; ring,
      show ((2 : ℕ) : ℝ) * ((a + 1) / 2) = a + 1 by push_cast; ring]

/-- Explicit affine inverse branch of the doubling map: $(x + 1)/2$ on `.A`, $x/2$ on `.B`. -/
noncomputable def wakeInvBranch (c : BinarySymbol) (x : ℝ) : ℝ :=
  match c with | .A => (x + 1) / 2 | .B => x / 2

lemma wakeInvBranch_def (c : BinarySymbol) :
    wakeInvBranch c = match c with | .A => fun x ↦ (x + 1) / 2 | .B => fun x ↦ x / 2 := by
  cases c <;> rfl

@[simp, grind =] lemma wakeInvBranch_A (x : ℝ) : wakeInvBranch .A x = (x + 1) / 2 := by rfl

@[simp, grind =] lemma wakeInvBranch_B (x : ℝ) : wakeInvBranch .B x = x / 2 := by rfl

@[continuity, fun_prop] theorem continuous_wakeInvBranch (c : BinarySymbol) :
    Continuous (wakeInvBranch c) := by
  cases c <;> [exact (continuous_id.add continuous_const).div_const 2;
    exact continuous_id.div_const 2]

theorem strictMono_wakeInvBranch (c : BinarySymbol) : StrictMono (wakeInvBranch c) := by
  cases c <;> intro x y hxy <;> dsimp [wakeInvBranch] <;> linarith

theorem circleMulMap_two_wakeInvBranch (c : BinarySymbol) (x : ℝ) :
    circleMulMap 2 ((wakeInvBranch c x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) := by
  cases c <;> rw [circleMulMap_coe]
  · rw [wakeInvBranch_A, show ((2 : ℕ) : ℝ) * ((x + 1) / 2) = x + (1 : ℤ) by push_cast; ring,
      UnitAddCircle.coe_add_int]
  · rw [wakeInvBranch_B, show ((2 : ℕ) : ℝ) * (x / 2) = x by push_cast; ring]

/-- `wakeInvBranch .A` maps $[b, a + 1]$ bijectively onto $[(b + 1) / 2, a / 2 + 1]$. -/
theorem bijOn_wakeInvBranch_A (a b : ℝ) :
    BijOn (wakeInvBranch .A) (Icc b (a + 1)) (Icc ((b + 1) / 2) (a / 2 + 1)) :=
  ⟨fun _ hx ↦ ⟨by rw [wakeInvBranch_A]; linarith [hx.1],
      by rw [wakeInvBranch_A]; linarith [hx.2]⟩,
    (strictMono_wakeInvBranch .A).injective.injOn,
    fun y hy ↦ ⟨2 * y - 1, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      by rw [wakeInvBranch_A]; ring⟩⟩

/-- `wakeInvBranch .B` maps $[b, a + 1]$ bijectively onto $[b / 2, (a + 1) / 2]$. -/
theorem bijOn_wakeInvBranch_B (a b : ℝ) :
    BijOn (wakeInvBranch .B) (Icc b (a + 1)) (Icc (b / 2) ((a + 1) / 2)) :=
  ⟨fun _ hx ↦ ⟨by rw [wakeInvBranch_B]; linarith [hx.1],
      by rw [wakeInvBranch_B]; linarith [hx.2]⟩,
    (strictMono_wakeInvBranch .B).injective.injOn,
    fun y hy ↦ ⟨2 * y, ⟨by linarith [hy.1], by linarith [hy.2]⟩,
      by rw [wakeInvBranch_B]; ring⟩⟩

/-- Restriction of `circleMulMap 2` as a homeomorphism from `closure (wakePiece a b c)` onto
`circleIcc b (a + 1)` whenever $a < b$ and $b - a < 1$. -/
noncomputable def wakeBranchHomeomorph {a b : ℝ} (hab : a < b) (hba : b - a < 1)
    (c : BinarySymbol) : closure (wakePiece a b c) ≃ₜ circleIcc b (a + 1) :=
  @Continuous.homeoOfEquivCompactToT2 _ _ _ _
    (isCompact_iff_compactSpace.mp isClosed_closure.isCompact) _
    (Equiv.ofBijective
      (fun z : closure (wakePiece a b c) ↦ (⟨circleMulMap 2 z.val,
        image_circleMulMap_closure_wakePiece hba c ▸ ⟨z.val, z.property, rfl⟩⟩ :
          circleIcc b (a + 1)))
      ⟨fun z₁ z₂ h ↦ Subtype.ext (injOn_circleMulMap_closure_wakePiece hab hba c z₁.property
          z₂.property (congr_arg Subtype.val h)),
        fun y ↦ by
          obtain ⟨x, hx, hxy⟩ :=
            (image_circleMulMap_closure_wakePiece hba c).symm.subset y.property
          exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)
    (((continuous_circleMulMap 2).comp continuous_subtypeVal).subtype_mk _)

lemma wakeBranchHomeomorph_def {a b : ℝ} (hab : a < b) (hba : b - a < 1) (c : BinarySymbol) :
    ⇑(wakeBranchHomeomorph hab hba c) = fun z : closure (wakePiece a b c) ↦
      (⟨circleMulMap 2 z.val,
        image_circleMulMap_closure_wakePiece hba c ▸ ⟨z.val, z.property, rfl⟩⟩ :
          circleIcc b (a + 1)) := by rfl

@[simp, grind =] lemma wakeBranchHomeomorph_apply {a b : ℝ} (hab : a < b) (hba : b - a < 1)
    (c : BinarySymbol) (z : closure (wakePiece a b c)) :
    (wakeBranchHomeomorph hab hba c z : UnitAddCircle) = circleMulMap 2 z.val := by rfl

/-- On $x \in [b, a + 1]$, `(wakeBranchHomeomorph hab hba c).symm` coincides with
`wakeInvBranch c x`. -/
theorem wakeBranchHomeomorph_symm_coe {a b : ℝ} (hab : a < b) (hba : b - a < 1)
    (c : BinarySymbol) {x : ℝ} (hx : x ∈ Icc b (a + 1)) :
    ((wakeBranchHomeomorph hab hba c).symm
        ⟨(x : UnitAddCircle), ⟨x, hx, rfl⟩⟩ : UnitAddCircle) =
      ((wakeInvBranch c x : ℝ) : UnitAddCircle) := by
  have hmem : ((wakeInvBranch c x : ℝ) : UnitAddCircle) ∈ closure (wakePiece a b c) := by
    rw [closure_wakePiece hba c]
    cases c <;> exact ⟨wakeInvBranch _ x, by
      first | exact (bijOn_wakeInvBranch_A a b).mapsTo hx
            | exact (bijOn_wakeInvBranch_B a b).mapsTo hx, rfl⟩
  refine injOn_circleMulMap_closure_wakePiece hab hba c
    ((wakeBranchHomeomorph hab hba c).symm _).property hmem ?_
  rw [← wakeBranchHomeomorph_apply hab hba c, Homeomorph.apply_symm_apply,
    circleMulMap_two_wakeInvBranch]
end BranchHomeomorphisms

/-! ### Concrete non-vacuity witnesses on Basilica $(1/3, 2/3)$ -/

section NonVacuityWitnesses
/-- Positive witness: $1/3 \in \Pi_1(1/3, 2/3)$ on `UnitAddCircle`. -/
theorem one_third_mem_piOne_basilica : ((1 / 3 : ℝ) : UnitAddCircle) ∈ piOne (1 / 3) (2 / 3) :=
  ⟨1 / 3, ⟨le_rfl, by norm_num⟩, rfl⟩

/-- Negative witness: $0 \notin \mathrm{Disc}(1/3, 2/3)$ on `UnitAddCircle`. -/
theorem zero_notMem_discLocus_basilica : (0 : UnitAddCircle) ∉ discLocus (1 / 3) (2 / 3) := by
  rw [discLocus_eq_iUnion_preimage_piOne (by norm_num) (by norm_num)]
  simp only [mem_iUnion, mem_preimage, mem_piOne_iff, mem_circleIcc_iff, mem_Icc, not_exists,
    not_and]
  intro m _ x hx hxe; rw [circleMulMap_iterate, circleMulMap_zero] at hxe
  linarith [eq_of_coe_eq_of_abs_sub_lt_one (by linarith [hx.1]) (by linarith [hx.2]) hxe]

/-- Positive witness: $1/6 \in \mathrm{Disc}(1/3, 2/3)$ on `UnitAddCircle`. -/
theorem one_sixth_mem_discLocus_basilica :
    ((1 / 6 : ℝ) : UnitAddCircle) ∈ discLocus (1 / 3) (2 / 3) := by
  rw [discLocus_eq_iUnion_preimage_piOne (by norm_num) (by norm_num)]
  refine mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨le_rfl, ?_⟩⟩
  rw [mem_preimage, Function.iterate_one, circleMulMap_coe]
  exact ⟨1 / 3, ⟨le_rfl, by norm_num⟩, by norm_num⟩

/-- Basilica kneading symbol at $n = 0$: $I^+_{1/3}(1/3)_0 = B$. -/
theorem angleCodingPlus_basilica_zero :
    angleCodingPlus (1 / 3) ((1 / 3 : ℝ) : UnitAddCircle) 0 = .B := by
  refine (angleCodingPlus_self_eq_B_iff (1 / 3) (m := 1) le_rfl).mpr ?_
  rw [(Int.floor_eq_iff (z := (0 : ℤ))).mpr ⟨by norm_num, by norm_num⟩]; exact ⟨0, rfl⟩

/-- Basilica kneading symbol at $n = 1$: $I^+_{1/3}(1/3)_1 = A$. -/
theorem angleCodingPlus_basilica_one :
    angleCodingPlus (1 / 3) ((1 / 3 : ℝ) : UnitAddCircle) 1 = .A := by
  refine (BinarySymbol.ne_iff_eq_opp (d := .B)).mp fun h ↦ ?_
  have hev := (angleCodingPlus_self_eq_B_iff (1 / 3) (m := 2) (by omega)).mp h
  rw [(Int.floor_eq_iff (z := (1 : ℤ))).mpr ⟨by norm_num, by norm_num⟩] at hev
  exact absurd hev (by decide)

/-- Basilica kneading symbol at $n = 0$ (left-continuous): $I^-_{2/3}(2/3)_0 = B$. -/
theorem angleCodingMinus_basilica_zero :
    angleCodingMinus (2 / 3) ((2 / 3 : ℝ) : UnitAddCircle) 0 = .B := by
  refine (angleCodingMinus_self_eq_B_iff (2 / 3) (m := 1) le_rfl).mpr ?_
  rw [(Int.ceil_eq_iff (z := (1 : ℤ))).mpr ⟨by norm_num, by norm_num⟩]; simp

/-- Basilica kneading symbol at $n = 1$ (left-continuous): $I^-_{2/3}(2/3)_1 = A$. -/
theorem angleCodingMinus_basilica_one :
    angleCodingMinus (2 / 3) ((2 / 3 : ℝ) : UnitAddCircle) 1 = .A := by
  refine (BinarySymbol.ne_iff_eq_opp (d := .B)).mp fun h ↦ ?_
  have hev := (angleCodingMinus_self_eq_B_iff (2 / 3) (m := 2) (by omega)).mp h
  rw [(Int.ceil_eq_iff (z := (2 : ℤ))).mpr ⟨by norm_num, by norm_num⟩] at hev
  exact absurd hev (by decide)
end NonVacuityWitnesses

end PaperLib.Dynamics
