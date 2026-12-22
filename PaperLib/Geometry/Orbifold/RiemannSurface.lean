module

public import PaperLib.GroupTheory.Presentation.FuchsianGroup
public import PaperLib.GroupTheory.Presentation.PuncturedSurface
public import Mathlib.Algebra.Order.Floor.Ring

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Orbifold Riemann Surface Signatures, Fundamental Group Presentations, and Differentials

This module formalizes non-cocompact orbifold Riemann surface signatures
$\sigma = (g; [m_1, \dots, m_r]; p)$, branching orders $\widehat{\mathbb{N}}^{>1}$,
the Euler measure and orbifold Euler characteristic, stratum counts, the finitely presented
orbifold surface fundamental group `Orbifold.OrbifoldSurfaceGroup`, canonical group isomorphism
bridges to `PaperLib.FuchsianSignature.CocompactGroup` ($p = 0$) and
`PaperLib.PresentedGroup.PuncturedSurfaceGroup` ($r = 0$), and the Riemann--Roch dimension formula
for holomorphic orbifold $k$-differentials.

## Main declarations

- `Orbifold.BranchOrder`, `Orbifold.BranchOrder.ofFinite`, `Orbifold.BranchOrder.cusp`,
  `Orbifold.BranchOrder.invRat`, `Orbifold.BranchOrder.ramificationDefect`,
  `Orbifold.BranchOrder.conformalWeight`: branching orders in $\mathbb{N}_{\ge 2} \cup \{\infty\}$
  with rational defect and conformal weight bounds.
- `Orbifold.RiemannSurfaceSignature`, `Orbifold.RiemannSurfaceSignature.IsOrdered`,
  `Orbifold.RiemannSurfaceSignature.ofRaw`, `Orbifold.RiemannSurfaceSignature.eulerMeasure`,
  `Orbifold.RiemannSurfaceSignature.orbifoldEulerChar`,
  `Orbifold.RiemannSurfaceSignature.IsHyperbolic`,
  `Orbifold.RiemannSurfaceSignature.stratumCount`: orbifold signatures, bridges to
  `PaperLib.FuchsianSignature`, hyperbolicity, and stratum counts.
- `Orbifold.OrbifoldGeneratingVector`, `Orbifold.OrbifoldSurfaceGroup`,
  `Orbifold.OrbifoldSurfaceGroup.lift`, `Orbifold.OrbifoldSurfaceGroup.homEquiv`,
  `Orbifold.OrbifoldSurfaceGroup.equivFuchsianCocompact`,
  `Orbifold.OrbifoldSurfaceGroup.equivPuncturedSurface`: orbifold generating vectors, presented
  surface groups, universal property, and cocompact/punctured bridges.
- `Orbifold.holomorphicDiffDim`, `Orbifold.holomorphicDiffDim_two`: Riemann--Roch dimension
  for holomorphic orbifold $k$-differentials and $k = 2$ quadratic differentials.
-/

public section

namespace Orbifold

open PaperLib (FuchsianSignature FuchsianGeneratingVector)

/-! ### 1. Orbifold Branching Orders -/

section BranchOrders

/-- Orbifold branching order in $\widehat{\mathbb{N}}^{>1} = (\mathbb{N} \setminus \{1\}) \cup
\{\infty\}$, encoding an elliptic cone point of order $m \ge 2$ or a parabolic cusp $\infty$. -/
@[ext]
structure BranchOrder : Type where
  /-- Underlying value in $\mathbb{N} \cup \{\infty\}$. -/
  val : WithTop ℕ
  /-- Every branching order is at least $2$. -/
  two_le : (2 : WithTop ℕ) ≤ val

namespace BranchOrder

@[simp] lemma mk_val (v : WithTop ℕ) (hv : (2 : WithTop ℕ) ≤ v) :
    (BranchOrder.mk v hv).val = v := (rfl)

/-- Decidable equality on `BranchOrder`. -/
@[expose, instance_reducible]
def instDecidableEq : DecidableEq BranchOrder := fun x y ↦
  decidable_of_iff (x.val = y.val) ⟨fun h ↦ BranchOrder.ext h, fun h ↦ congrArg BranchOrder.val h⟩

attribute [instance] instDecidableEq

/-- Construct a finite elliptic branching order from $m \ge 2$. -/
def ofFinite (m : ℕ) (hm : 2 ≤ m) : BranchOrder := ⟨(m : WithTop ℕ), WithTop.coe_le_coe.mpr hm⟩

lemma ofFinite_def (m : ℕ) (hm : 2 ≤ m) :
    ofFinite m hm = ⟨(m : WithTop ℕ), WithTop.coe_le_coe.mpr hm⟩ := (rfl)

@[simp, grind =] lemma val_ofFinite (m : ℕ) (hm : 2 ≤ m) :
    (ofFinite m hm).val = (m : WithTop ℕ) := by rw [ofFinite_def, mk_val]

/-- The parabolic cusp branching order $\infty$. -/
def cusp : BranchOrder := ⟨⊤, le_top⟩

lemma cusp_def : cusp = ⟨⊤, le_top⟩ := (rfl)

@[simp, grind =] lemma val_cusp : cusp.val = ⊤ := by rw [cusp_def, mk_val]

/-- Default `Inhabited` instance on `BranchOrder`, given by `cusp`. -/
instance instInhabited : Inhabited BranchOrder := ⟨cusp⟩

/-- `BranchOrder` is nontrivial. -/
instance instNontrivial : Nontrivial BranchOrder := by
  refine ⟨ofFinite 2 le_rfl, cusp, fun h ↦ ?_⟩
  have hv := congrArg BranchOrder.val h
  simp at hv

/-- Predicate asserting that a branching order is finite ($m \in \mathbb{N}_{\ge 2}$). -/
def isFinite (b : BranchOrder) : Prop := b.val ≠ ⊤

@[simp, grind =] lemma isFinite_iff (b : BranchOrder) : b.isFinite ↔ b.val ≠ ⊤ := Iff.rfl

/-- Predicate asserting that a branching order represents a cusp ($m = \infty$). -/
def isCusp (b : BranchOrder) : Prop := b.val = ⊤

@[simp, grind =] lemma isCusp_iff (b : BranchOrder) : b.isCusp ↔ b.val = ⊤ := Iff.rfl

/-- Reciprocal branching order $1/m \in \mathbb{Q}$, taking value $0$ at $\infty$. -/
def invRat (b : BranchOrder) : ℚ := 1 / ((b.val.untopD 0 : ℕ) : ℚ)

lemma invRat_def (b : BranchOrder) : b.invRat = 1 / ((b.val.untopD 0 : ℕ) : ℚ) := (rfl)

@[simp, grind =] lemma invRat_cusp : cusp.invRat = 0 := by
  rw [invRat_def, val_cusp, WithTop.untopD_top]; norm_num

@[simp, grind =] lemma invRat_ofFinite (m : ℕ) (hm : 2 ≤ m) :
    (ofFinite m hm).invRat = 1 / (m : ℚ) := by
  rw [invRat_def, val_ofFinite]; rfl

lemma invRat_eq_zero_iff (b : BranchOrder) : b.invRat = 0 ↔ b.isCusp := by
  by_cases h : b.val = ⊤
  · simp [invRat_def, isCusp_iff, h]
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp h
    have hm2 : 2 ≤ m := WithTop.coe_le_coe.mp (hm.symm ▸ b.two_le)
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    rw [invRat_def, isCusp_iff, ← hm, WithTop.untopD_coe]
    simp [ne_of_gt hm_pos]

lemma invRat_nonneg (b : BranchOrder) : 0 ≤ b.invRat := by rw [invRat_def]; positivity

lemma invRat_le_half (b : BranchOrder) : b.invRat ≤ 1 / 2 := by
  by_cases h : b.val = ⊤
  · rw [invRat_def, h, WithTop.untopD_top]; norm_num
  · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp h
    have hm2 : (2 : ℚ) ≤ (m : ℚ) := by
      exact_mod_cast WithTop.coe_le_coe.mp (hm.symm ▸ b.two_le)
    rw [invRat_def, ← hm, WithTop.untopD_coe]
    exact one_div_le_one_div_of_le (by norm_num) hm2

/-- Ramification defect $1 - 1/m \in \mathbb{Q}$, equal to $1$ at a cusp. -/
def ramificationDefect (b : BranchOrder) : ℚ := 1 - b.invRat

lemma ramificationDefect_def (b : BranchOrder) : b.ramificationDefect = 1 - b.invRat := (rfl)

@[simp, grind =] lemma ramificationDefect_cusp : cusp.ramificationDefect = 1 := by
  simp [ramificationDefect_def]

@[simp, grind =] lemma ramificationDefect_ofFinite (m : ℕ) (hm : 2 ≤ m) :
    (ofFinite m hm).ramificationDefect = 1 - 1 / (m : ℚ) := by simp [ramificationDefect_def]

theorem ramificationDefect_ofFinite_eq_fuchsian {m : ℕ} (hm : 2 ≤ m) :
    (ofFinite m hm).ramificationDefect = FuchsianSignature.ramificationDefect m := by
  rw [ramificationDefect_ofFinite, FuchsianSignature.ramificationDefect_eq_one_sub_one_div]

theorem half_le_ramificationDefect (b : BranchOrder) : (1 : ℚ) / 2 ≤ b.ramificationDefect := by
  rw [ramificationDefect_def]; linarith [b.invRat_le_half]

theorem ramificationDefect_pos (b : BranchOrder) : 0 < b.ramificationDefect := by
  linarith [b.half_le_ramificationDefect]

theorem ramificationDefect_le_one (b : BranchOrder) : b.ramificationDefect ≤ 1 := by
  rw [ramificationDefect_def]; linarith [b.invRat_nonneg]

theorem ramificationDefect_eq_one_iff (b : BranchOrder) : b.ramificationDefect = 1 ↔ b.isCusp := by
  rw [ramificationDefect_def, sub_eq_self, invRat_eq_zero_iff]

theorem ramificationDefect_lt_one_iff (b : BranchOrder) :
    b.ramificationDefect < 1 ↔ b.isFinite := by
  rw [lt_iff_le_and_ne, and_iff_right b.ramificationDefect_le_one, ne_eq,
    ramificationDefect_eq_one_iff, isCusp_iff, isFinite_iff]

theorem ramificationDefect_mono {b₁ b₂ : BranchOrder} (h : b₁.val ≤ b₂.val) :
    b₁.ramificationDefect ≤ b₂.ramificationDefect := by
  by_cases h₂ : b₂.val = ⊤
  · have htop : b₂.ramificationDefect = 1 := by
      rw [ramificationDefect_def, invRat_def, h₂, WithTop.untopD_top]; norm_num
    rw [htop]; exact b₁.ramificationDefect_le_one
  · obtain ⟨m₂, hm₂⟩ := WithTop.ne_top_iff_exists.mp h₂
    have h₁ : b₁.val ≠ ⊤ := ne_top_of_le_ne_top h₂ h
    obtain ⟨m₁, hm₁⟩ := WithTop.ne_top_iff_exists.mp h₁
    have hm₁_pos : (0 : ℚ) < (m₁ : ℚ) := by
      have : 2 ≤ m₁ := WithTop.coe_le_coe.mp (hm₁.symm ▸ b₁.two_le)
      exact_mod_cast (by omega : 0 < m₁)
    have hm₁₂ : (m₁ : ℚ) ≤ (m₂ : ℚ) := by
      exact_mod_cast WithTop.coe_le_coe.mp (hm₁.symm ▸ hm₂.symm ▸ h)
    rw [ramificationDefect_def, ramificationDefect_def, invRat_def, invRat_def,
      ← hm₁, ← hm₂, WithTop.untopD_coe, WithTop.untopD_coe]
    linarith [one_div_le_one_div_of_le hm₁_pos hm₁₂]

/-- Conformal weight $1 - 1/m^2 \in \mathbb{Q}$, equal to $1$ at a cusp. -/
def conformalWeight (b : BranchOrder) : ℚ := 1 - b.invRat ^ 2

lemma conformalWeight_def (b : BranchOrder) : b.conformalWeight = 1 - b.invRat ^ 2 := (rfl)

@[simp, grind =] lemma conformalWeight_cusp : cusp.conformalWeight = 1 := by
  simp [conformalWeight_def]

@[simp, grind =] lemma conformalWeight_ofFinite (m : ℕ) (hm : 2 ≤ m) :
    (ofFinite m hm).conformalWeight = 1 - 1 / (m : ℚ) ^ 2 := by
  simp [conformalWeight_def]

theorem three_quarters_le_conformalWeight (b : BranchOrder) : (3 : ℚ) / 4 ≤ b.conformalWeight := by
  rw [conformalWeight_def]; have h0 := b.invRat_nonneg; have h1 := b.invRat_le_half; nlinarith

theorem conformalWeight_pos (b : BranchOrder) : 0 < b.conformalWeight := by
  linarith [b.three_quarters_le_conformalWeight]

theorem conformalWeight_le_one (b : BranchOrder) : b.conformalWeight ≤ 1 := by
  rw [conformalWeight_def]; linarith [sq_nonneg b.invRat]

theorem conformalWeight_eq_one_iff (b : BranchOrder) : b.conformalWeight = 1 ↔ b.isCusp := by
  rw [conformalWeight_def, sub_eq_self, sq_eq_zero_iff, invRat_eq_zero_iff]

theorem conformalWeight_lt_one_iff (b : BranchOrder) : b.conformalWeight < 1 ↔ b.isFinite := by
  rw [lt_iff_le_and_ne, and_iff_right b.conformalWeight_le_one, ne_eq, conformalWeight_eq_one_iff,
    isCusp_iff, isFinite_iff]

theorem ramificationDefect_le_conformalWeight (b : BranchOrder) :
    b.ramificationDefect ≤ b.conformalWeight := by
  rw [ramificationDefect_def, conformalWeight_def]
  have h0 := b.invRat_nonneg; have h1 := b.invRat_le_half; nlinarith

theorem conformalWeight_mono {b₁ b₂ : BranchOrder} (h : b₁.val ≤ b₂.val) :
    b₁.conformalWeight ≤ b₂.conformalWeight := by
  rw [conformalWeight_def, conformalWeight_def]
  have hmono := ramificationDefect_mono h
  rw [ramificationDefect_def, ramificationDefect_def] at hmono
  have h1 := b₁.invRat_nonneg; have h2 := b₂.invRat_nonneg; nlinarith

end BranchOrder

end BranchOrders

/-! ### 2. Non-Cocompact Orbifold Riemann Surface Signatures -/

section Signatures

/-- Signature $\sigma = (g; [m_1, \dots, m_r]; p)$ of a finite-type orbifold Riemann surface of
genus $g$, elliptic branch periods $[m_1, \dots, m_r]$, and $p$ parabolic cusps. -/
@[ext]
structure RiemannSurfaceSignature : Type where
  /-- Genus $g \in \mathbb{N}$ of the underlying compactified Riemann surface. -/
  genus : ℕ
  /-- List $[m_1, \dots, m_r]$ of finite elliptic branch periods. -/
  branchPeriods : List ℕ
  /-- Number $p \in \mathbb{N}$ of parabolic cusps. -/
  numCusps : ℕ

namespace RiemannSurfaceSignature

@[simp] lemma mk_genus (g : ℕ) (periods : List ℕ) (p : ℕ) :
    (RiemannSurfaceSignature.mk g periods p).genus = g := (rfl)

@[simp] lemma mk_branchPeriods (g : ℕ) (periods : List ℕ) (p : ℕ) :
    (RiemannSurfaceSignature.mk g periods p).branchPeriods = periods := (rfl)

@[simp] lemma mk_numCusps (g : ℕ) (periods : List ℕ) (p : ℕ) :
    (RiemannSurfaceSignature.mk g periods p).numCusps = p := (rfl)

/-- Decidable equality on `RiemannSurfaceSignature`. -/
@[expose, instance_reducible]
def instDecidableEq : DecidableEq RiemannSurfaceSignature := fun x y ↦
  decidable_of_iff (x.genus = y.genus ∧ x.branchPeriods = y.branchPeriods ∧ x.numCusps = y.numCusps)
    ⟨fun ⟨hg, hb, hp⟩ ↦ RiemannSurfaceSignature.ext hg hb hp,
      fun h ↦ ⟨congrArg _ h, congrArg _ h, congrArg _ h⟩⟩

attribute [instance] instDecidableEq

/-- Default `Inhabited` instance on `RiemannSurfaceSignature`. -/
instance instInhabited : Inhabited RiemannSurfaceSignature := ⟨⟨0, [], 0⟩⟩

/-- `RiemannSurfaceSignature` is nontrivial. -/
instance instNontrivial : Nontrivial RiemannSurfaceSignature := ⟨⟨0, [], 0⟩, ⟨1, [], 0⟩, by decide⟩

/-- Mixin class stating that every elliptic period satisfies $m_j \ge 2$ and the branch periods
are non-decreasing. -/
class IsOrdered (σ : RiemannSurfaceSignature) : Prop where
  /-- Every elliptic branch period is at least $2$. -/
  two_le_mem : ∀ m ∈ σ.branchPeriods, 2 ≤ m
  /-- Branch periods appear in non-decreasing order. -/
  pairwise_le : σ.branchPeriods.Pairwise (· ≤ ·)

theorem isOrdered_iff (σ : RiemannSurfaceSignature) :
    σ.IsOrdered ↔ (∀ m ∈ σ.branchPeriods, 2 ≤ m) ∧ σ.branchPeriods.Pairwise (· ≤ ·) :=
  ⟨fun h ↦ ⟨h.two_le_mem, h.pairwise_le⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Decidability of `RiemannSurfaceSignature.IsOrdered`. -/
@[expose, instance_reducible]
def instDecidableIsOrdered (σ : RiemannSurfaceSignature) : Decidable σ.IsOrdered :=
  decidable_of_iff ((∀ m ∈ σ.branchPeriods, 2 ≤ m) ∧ σ.branchPeriods.Pairwise (· ≤ ·))
    (isOrdered_iff σ).symm

attribute [instance] instDecidableIsOrdered

/-- Canonical constructor sorting raw elliptic periods non-decreasingly via insertion sort. -/
def ofRaw (g : ℕ) (periods : List ℕ) (p : ℕ) : RiemannSurfaceSignature :=
  ⟨g, periods.insertionSort (· ≤ ·), p⟩

lemma ofRaw_def (g : ℕ) (periods : List ℕ) (p : ℕ) :
    ofRaw g periods p = ⟨g, periods.insertionSort (· ≤ ·), p⟩ := (rfl)

@[simp, grind =] lemma genus_ofRaw (g : ℕ) (periods : List ℕ) (p : ℕ) :
    (ofRaw g periods p).genus = g := by simp [ofRaw_def]

@[simp, grind =] lemma branchPeriods_ofRaw (g : ℕ) (periods : List ℕ) (p : ℕ) :
    (ofRaw g periods p).branchPeriods = periods.insertionSort (· ≤ ·) := by simp [ofRaw_def]

@[simp, grind =] lemma numCusps_ofRaw (g : ℕ) (periods : List ℕ) (p : ℕ) :
    (ofRaw g periods p).numCusps = p := by simp [ofRaw_def]

theorem isOrdered_ofRaw {g p : ℕ} {periods : List ℕ} (h : ∀ m ∈ periods, 2 ≤ m) :
    (ofRaw g periods p).IsOrdered :=
  ⟨fun m hm ↦ h m ((List.mem_insertionSort (· ≤ ·)).mp (by simpa using hm)),
    by simpa using List.pairwise_insertionSort (· ≤ ·) periods⟩

/-- Number of elliptic branch points $r$. -/
def numElliptic (σ : RiemannSurfaceSignature) : ℕ := σ.branchPeriods.length

lemma numElliptic_def (σ : RiemannSurfaceSignature) :
    σ.numElliptic = σ.branchPeriods.length := (rfl)

/-- Total number of marked points $r + p$ (elliptic branch points plus cusps). -/
def numMarked (σ : RiemannSurfaceSignature) : ℕ := σ.branchPeriods.length + σ.numCusps

lemma numMarked_def (σ : RiemannSurfaceSignature) :
    σ.numMarked = σ.branchPeriods.length + σ.numCusps := (rfl)

theorem numMarked_eq_numElliptic_add (σ : RiemannSurfaceSignature) :
    σ.numMarked = σ.numElliptic + σ.numCusps := by rw [numMarked_def, numElliptic_def]

/-- List of `BranchOrder` values associated to the elliptic branch periods of $\sigma$. -/
def branchOrderList (σ : RiemannSurfaceSignature) (h : ∀ m ∈ σ.branchPeriods, 2 ≤ m) :
    List BranchOrder :=
  σ.branchPeriods.attach.map (fun x ↦ BranchOrder.ofFinite x.val (h x.val x.property))

lemma branchOrderList_def (σ : RiemannSurfaceSignature) (h : ∀ m ∈ σ.branchPeriods, 2 ≤ m) :
    σ.branchOrderList h =
      σ.branchPeriods.attach.map (fun x ↦ BranchOrder.ofFinite x.val (h x.val x.property)) := (rfl)

@[simp, grind =] lemma length_branchOrderList (σ : RiemannSurfaceSignature)
    (h : ∀ m ∈ σ.branchPeriods, 2 ≤ m) : (σ.branchOrderList h).length = σ.branchPeriods.length := by
  simp [branchOrderList_def]

private lemma sum_attach_ramificationDefect :
    ∀ (l : List ℕ) (h : ∀ m ∈ l, 2 ≤ m),
      ((l.attach.map (fun x ↦ BranchOrder.ofFinite x.val (h x.val x.property))).map
        BranchOrder.ramificationDefect).sum =
        (l.map FuchsianSignature.ramificationDefect).sum
  | [], _ => by simp
  | a :: t, h => by
    simp only [List.attach_cons, List.map_cons, List.map_map, List.sum_cons,
      BranchOrder.ramificationDefect_ofFinite_eq_fuchsian (h a List.mem_cons_self)]
    congr 1
    have ih := sum_attach_ramificationDefect t (fun m hm ↦ h m (List.mem_cons_of_mem a hm))
    simpa [List.map_map] using ih

theorem sum_ramificationDefect_branchOrderList (σ : RiemannSurfaceSignature)
    (h : ∀ m ∈ σ.branchPeriods, 2 ≤ m) :
    ((σ.branchOrderList h).map BranchOrder.ramificationDefect).sum =
      (σ.branchPeriods.map FuchsianSignature.ramificationDefect).sum := by
  rw [branchOrderList_def]; exact sum_attach_ramificationDefect σ.branchPeriods h

/-- Underlying cocompact `FuchsianSignature` obtained by forgetting the cusps. -/
def toFuchsianSignature (σ : RiemannSurfaceSignature) : FuchsianSignature :=
  ⟨σ.genus, σ.branchPeriods⟩

lemma toFuchsianSignature_def (σ : RiemannSurfaceSignature) :
    σ.toFuchsianSignature = ⟨σ.genus, σ.branchPeriods⟩ := (rfl)

@[simp, grind =] lemma orbitGenus_toFuchsianSignature (σ : RiemannSurfaceSignature) :
    σ.toFuchsianSignature.orbitGenus = σ.genus := by simp [toFuchsianSignature_def]

@[simp, grind =] lemma branchPeriods_toFuchsianSignature (σ : RiemannSurfaceSignature) :
    σ.toFuchsianSignature.branchPeriods = σ.branchPeriods := by simp [toFuchsianSignature_def]

/-- Preserves the `IsOrdered` ordering hypothesis under `toFuchsianSignature`. -/
instance instIsOrderedToFuchsianSignature (σ : RiemannSurfaceSignature) [h : σ.IsOrdered] :
    σ.toFuchsianSignature.IsOrdered :=
  ⟨by simpa using h.two_le_mem, by simpa using h.pairwise_le⟩

/-- Lift a cocompact `FuchsianSignature` together with $p$ cusps to `RiemannSurfaceSignature`. -/
def ofFuchsianSignature (s : FuchsianSignature) (p : ℕ) : RiemannSurfaceSignature :=
  ⟨s.orbitGenus, s.branchPeriods, p⟩

lemma ofFuchsianSignature_def (s : FuchsianSignature) (p : ℕ) :
    ofFuchsianSignature s p = ⟨s.orbitGenus, s.branchPeriods, p⟩ := (rfl)

@[simp, grind =] lemma toFuchsianSignature_ofFuchsianSignature (s : FuchsianSignature) (p : ℕ) :
    (ofFuchsianSignature s p).toFuchsianSignature = s := by
  ext <;> simp [ofFuchsianSignature_def]

/-- Normalized hyperbolic Euler measure $\mu(\sigma) = 2g - 2 + p + \sum_{j=1}^r (1 - 1/m_j)$. -/
def eulerMeasure (σ : RiemannSurfaceSignature) : ℚ :=
  2 * (σ.genus : ℚ) - 2 + (σ.numCusps : ℚ) +
    (σ.branchPeriods.map FuchsianSignature.ramificationDefect).sum

lemma eulerMeasure_def (σ : RiemannSurfaceSignature) :
    σ.eulerMeasure = 2 * (σ.genus : ℚ) - 2 + (σ.numCusps : ℚ) +
      (σ.branchPeriods.map FuchsianSignature.ramificationDefect).sum := (rfl)

@[simp, grind =] theorem eulerMeasure_ofRaw (g : ℕ) (periods : List ℕ) (p : ℕ) :
    (ofRaw g periods p).eulerMeasure =
      (⟨g, periods, p⟩ : RiemannSurfaceSignature).eulerMeasure := by
  simp only [eulerMeasure_def, genus_ofRaw, numCusps_ofRaw, branchPeriods_ofRaw]
  rw [((List.perm_insertionSort (· ≤ ·) periods).map FuchsianSignature.ramificationDefect).sum_eq]

/-- Orbifold Euler characteristic $\chi_{\mathrm{orb}}(\sigma) = -\mu(\sigma)$. -/
def orbifoldEulerChar (σ : RiemannSurfaceSignature) : ℚ := -σ.eulerMeasure

lemma orbifoldEulerChar_def (σ : RiemannSurfaceSignature) :
    σ.orbifoldEulerChar = -σ.eulerMeasure := (rfl)

theorem eulerMeasure_eq_neg_orbifoldEulerChar (σ : RiemannSurfaceSignature) :
    σ.eulerMeasure = -σ.orbifoldEulerChar := by rw [orbifoldEulerChar_def, neg_neg]

/-- Hyperbolicity predicate $\mu(\sigma) > 0$ for an orbifold Riemann surface signature. -/
def IsHyperbolic (σ : RiemannSurfaceSignature) : Prop := 0 < σ.eulerMeasure

@[simp, grind =] lemma isHyperbolic_iff (σ : RiemannSurfaceSignature) :
    σ.IsHyperbolic ↔ 0 < σ.eulerMeasure := Iff.rfl

theorem isHyperbolic_iff_orbifoldEulerChar_lt_zero (σ : RiemannSurfaceSignature) :
    σ.IsHyperbolic ↔ σ.orbifoldEulerChar < 0 := by
  rw [isHyperbolic_iff, eulerMeasure_eq_neg_orbifoldEulerChar, Left.neg_pos_iff]

theorem eulerMeasure_eq_toFuchsian_add_numCusps (σ : RiemannSurfaceSignature) :
    σ.eulerMeasure = σ.toFuchsianSignature.eulerMeasure + (σ.numCusps : ℚ) := by
  rw [eulerMeasure_def, FuchsianSignature.eulerMeasure_def, orbitGenus_toFuchsianSignature,
    branchPeriods_toFuchsianSignature]; ring

theorem eulerMeasure_of_numCusps_eq_zero {σ : RiemannSurfaceSignature} (h : σ.numCusps = 0) :
    σ.eulerMeasure = σ.toFuchsianSignature.eulerMeasure := by
  rw [eulerMeasure_eq_toFuchsian_add_numCusps, h, Nat.cast_zero, add_zero]

theorem orbifoldEulerChar_of_numCusps_eq_zero {σ : RiemannSurfaceSignature} (h : σ.numCusps = 0) :
    σ.orbifoldEulerChar = σ.toFuchsianSignature.orbifoldEulerChar := by
  rw [orbifoldEulerChar_def, FuchsianSignature.orbifoldEulerChar_def,
    eulerMeasure_of_numCusps_eq_zero h]

theorem orbifoldEulerChar_of_branchPeriods_eq_nil {σ : RiemannSurfaceSignature}
    (h : σ.branchPeriods = []) :
    σ.orbifoldEulerChar = 2 - 2 * (σ.genus : ℚ) - (σ.numCusps : ℚ) := by
  rw [orbifoldEulerChar_def, eulerMeasure_def, h]; simp; ring

theorem isHyperbolic_of_toFuchsianSignature {σ : RiemannSurfaceSignature}
    (h : σ.toFuchsianSignature.IsHyperbolic) : σ.IsHyperbolic := by
  rw [isHyperbolic_iff, eulerMeasure_eq_toFuchsian_add_numCusps]
  have h1 : 0 < σ.toFuchsianSignature.eulerMeasure := h
  have h2 : (0 : ℚ) ≤ (σ.numCusps : ℚ) := Nat.cast_nonneg _
  linarith

/-- Stratum multiplicity counting occurrences of a finite order $m \in \mathbb{N}$ among
`σ.branchPeriods` and returning `σ.numCusps` at $m = \infty$. -/
def stratumCount (σ : RiemannSurfaceSignature) (m : WithTop ℕ) : ℕ :=
  if m = ⊤ then σ.numCusps else σ.branchPeriods.count (m.untopD 0)

lemma stratumCount_def (σ : RiemannSurfaceSignature) (m : WithTop ℕ) :
    σ.stratumCount m = if m = ⊤ then σ.numCusps else σ.branchPeriods.count (m.untopD 0) := (rfl)

@[simp, grind =] lemma stratumCount_top (σ : RiemannSurfaceSignature) :
    σ.stratumCount ⊤ = σ.numCusps := by simp [stratumCount_def]

@[simp, grind =] lemma stratumCount_coe (σ : RiemannSurfaceSignature) (k : ℕ) :
    σ.stratumCount (k : WithTop ℕ) = σ.branchPeriods.count k := by
  rw [stratumCount_def, ite_eq_right_iff.mpr fun h ↦ absurd h (WithTop.natCast_ne_top k)]; rfl

private lemma sum_list_count_eq_length :
    ∀ (l : List ℕ) (S : Finset ℕ), (∀ k ∈ l, k ∈ S) → ∑ k ∈ S, l.count k = l.length
  | [], S, _ => by simp
  | a :: l, S, hS => by
    have ha : a ∈ S := hS a List.mem_cons_self
    have ih := sum_list_count_eq_length l S fun k hk ↦ hS k (List.mem_cons_of_mem a hk)
    simp_rw [List.count_cons, beq_iff_eq, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq S a (fun _ ↦ 1), ite_eq_left_iff.mpr fun h ↦ absurd ha h, ih,
      List.length_cons]

theorem finset_sum_stratumCount_coe {σ : RiemannSurfaceSignature} {S : Finset ℕ}
    (hS : ∀ k ∈ σ.branchPeriods, k ∈ S) :
    ∑ k ∈ S, σ.stratumCount (k : WithTop ℕ) = σ.branchPeriods.length := by
  simp_rw [stratumCount_coe]; exact sum_list_count_eq_length σ.branchPeriods S hS

theorem sum_finite_stratumCount (σ : RiemannSurfaceSignature) :
    (σ.branchPeriods.dedup.map (fun k : ℕ ↦ σ.stratumCount (k : WithTop ℕ))).sum =
      σ.branchPeriods.length := by
  classical
  have hnd : σ.branchPeriods.dedup.Nodup := List.nodup_dedup σ.branchPeriods
  rw [← List.sum_toFinset (fun k : ℕ ↦ σ.stratumCount (k : WithTop ℕ)) hnd]
  exact finset_sum_stratumCount_coe fun k hk ↦ List.mem_toFinset.mpr (List.mem_dedup.mpr hk)

end RiemannSurfaceSignature

end Signatures

/-! ### 3. Orbifold Fundamental Group Presentations and Bridges -/

section GeneratingVectors

/-- Generator vector $(a_1, \dots, a_g; b_1, \dots, b_g; c_1, \dots, c_r; p_1, \dots, p_n)$ in
a group $G$ of orbifold Riemann surface signature $\sigma = (g; [m_1, \dots, m_r]; n)$. -/
@[ext]
structure OrbifoldGeneratingVector (G : Type*) (σ : RiemannSurfaceSignature) where
  /-- Handle generators $a_1, \dots, a_g$. -/
  a : Fin σ.genus → G
  /-- Handle generators $b_1, \dots, b_g$. -/
  b : Fin σ.genus → G
  /-- Elliptic branch generators $c_1, \dots, c_r$. -/
  c : Fin σ.branchPeriods.length → G
  /-- Parabolic cusp generators $p_1, \dots, p_n$. -/
  p : Fin σ.numCusps → G

namespace OrbifoldGeneratingVector

section CarrierAPI

variable {H : Type*} {σ : RiemannSurfaceSignature}

@[simp] lemma mk_a (a b : Fin σ.genus → H) (c : Fin σ.branchPeriods.length → H)
    (p : Fin σ.numCusps → H) : (mk a b c p).a = a := (rfl)

@[simp] lemma mk_b (a b : Fin σ.genus → H) (c : Fin σ.branchPeriods.length → H)
    (p : Fin σ.numCusps → H) : (mk a b c p).b = b := (rfl)

@[simp] lemma mk_c (a b : Fin σ.genus → H) (c : Fin σ.branchPeriods.length → H)
    (p : Fin σ.numCusps → H) : (mk a b c p).c = c := (rfl)

@[simp] lemma mk_p (a b : Fin σ.genus → H) (c : Fin σ.branchPeriods.length → H)
    (p : Fin σ.numCusps → H) : (mk a b c p).p = p := (rfl)

/-- Set of all handle, elliptic, and cusp generators occurring in `v`. -/
def generatorSet (v : OrbifoldGeneratingVector H σ) : Set H :=
  Set.range v.a ∪ Set.range v.b ∪ Set.range v.c ∪ Set.range v.p

lemma generatorSet_def (v : OrbifoldGeneratingVector H σ) :
    v.generatorSet = Set.range v.a ∪ Set.range v.b ∪ Set.range v.c ∪ Set.range v.p := (rfl)

@[simp, grind =] lemma mem_generatorSet_iff (v : OrbifoldGeneratingVector H σ) (x : H) :
    x ∈ v.generatorSet ↔
      (∃ i, v.a i = x) ∨ (∃ i, v.b i = x) ∨ (∃ j, v.c j = x) ∨ (∃ k, v.p k = x) := by
  simp [generatorSet_def, or_assoc]

end CarrierAPI

section GroupAPI

open scoped commutatorElement

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G''] {σ : RiemannSurfaceSignature}

/-- Ordered product $\prod_{i=1}^g [a_i, b_i]$ of the hyperbolic handle commutators. -/
def hyperbolicProd (v : OrbifoldGeneratingVector G σ) : G :=
  (List.ofFn (fun i : Fin σ.genus ↦ ⁅v.a i, v.b i⁆)).prod

lemma hyperbolicProd_def (v : OrbifoldGeneratingVector G σ) :
    v.hyperbolicProd = (List.ofFn (fun i : Fin σ.genus ↦ ⁅v.a i, v.b i⁆)).prod := (rfl)

/-- Ordered product $\prod_{j=1}^r c_j$ of the elliptic branch generators. -/
def branchProd (v : OrbifoldGeneratingVector G σ) : G := (List.ofFn v.c).prod

lemma branchProd_def (v : OrbifoldGeneratingVector G σ) :
    v.branchProd = (List.ofFn v.c).prod := (rfl)

/-- Ordered product $\prod_{k=1}^n p_k$ of the parabolic cusp generators. -/
def cuspProd (v : OrbifoldGeneratingVector G σ) : G := (List.ofFn v.p).prod

lemma cuspProd_def (v : OrbifoldGeneratingVector G σ) : v.cuspProd = (List.ofFn v.p).prod := (rfl)

/-- Long surface relation product $P_{\mathrm{hyp}}(v) P_{\mathrm{br}}(v) P_{\mathrm{cusp}}(v)$. -/
def longProd (v : OrbifoldGeneratingVector G σ) : G :=
  v.hyperbolicProd * v.branchProd * v.cuspProd

lemma longProd_def (v : OrbifoldGeneratingVector G σ) :
    v.longProd = v.hyperbolicProd * v.branchProd * v.cuspProd := (rfl)

/-- Orbifold surface group relations: $c_j^{m_j} = 1$ for every $j$ and
$P_{\mathrm{long}}(v) = 1$. -/
def SatisfiesRel (v : OrbifoldGeneratingVector G σ) : Prop :=
  (∀ j : Fin σ.branchPeriods.length, (v.c j) ^ (σ.branchPeriods.get j) = 1) ∧ v.longProd = 1

@[simp, grind =] theorem satisfiesRel_iff (v : OrbifoldGeneratingVector G σ) :
    v.SatisfiesRel ↔
      (∀ j : Fin σ.branchPeriods.length, (v.c j) ^ (σ.branchPeriods.get j) = 1) ∧
        v.longProd = 1 := Iff.rfl

/-- Exact elliptic branch-order preservation $\mathrm{ord}(c_j) = m_j$ for every $j$. -/
def PreservesBranchOrders (v : OrbifoldGeneratingVector G σ) : Prop :=
  ∀ j : Fin σ.branchPeriods.length, orderOf (v.c j) = σ.branchPeriods.get j

@[simp, grind =] theorem preservesBranchOrders_iff (v : OrbifoldGeneratingVector G σ) :
    v.PreservesBranchOrders ↔
      ∀ j : Fin σ.branchPeriods.length, orderOf (v.c j) = σ.branchPeriods.get j := Iff.rfl

/-- Group generation predicate: `Subgroup.closure v.generatorSet = ⊤`. -/
def GeneratesGroup (v : OrbifoldGeneratingVector G σ) : Prop := Subgroup.closure v.generatorSet = ⊤

@[simp, grind =] lemma generatesGroup_iff (v : OrbifoldGeneratingVector G σ) :
    v.GeneratesGroup ↔ Subgroup.closure v.generatorSet = ⊤ := Iff.rfl

/-- Predicate stating that `v` is an orbifold generating vector for $G$ of signature $\sigma$. -/
def IsGeneratingVector (v : OrbifoldGeneratingVector G σ) : Prop :=
  v.PreservesBranchOrders ∧ v.longProd = 1 ∧ v.GeneratesGroup

@[simp, grind =] theorem isGeneratingVector_iff (v : OrbifoldGeneratingVector G σ) :
    v.IsGeneratingVector ↔ v.PreservesBranchOrders ∧ v.longProd = 1 ∧ v.GeneratesGroup := Iff.rfl

theorem IsGeneratingVector.satisfiesRel {v : OrbifoldGeneratingVector G σ}
    (hv : v.IsGeneratingVector) : v.SatisfiesRel :=
  ⟨fun j ↦ by rw [← hv.1 j, pow_orderOf_eq_one], hv.2.1⟩

/-- Componentwise pushforward $f_*(v)$ along a group homomorphism $f : G \to^* G'$. -/
def map (f : G →* G') (v : OrbifoldGeneratingVector G σ) : OrbifoldGeneratingVector G' σ :=
  ⟨fun i ↦ f (v.a i), fun i ↦ f (v.b i), fun j ↦ f (v.c j), fun k ↦ f (v.p k)⟩

lemma map_def (f : G →* G') (v : OrbifoldGeneratingVector G σ) :
    v.map f = ⟨fun i ↦ f (v.a i), fun i ↦ f (v.b i), fun j ↦ f (v.c j), fun k ↦ f (v.p k)⟩ :=
  (rfl)

@[simp, grind =] lemma map_a (f : G →* G') (v : OrbifoldGeneratingVector G σ) (i : Fin σ.genus) :
    (v.map f).a i = f (v.a i) := by simp [map_def]

@[simp, grind =] lemma map_b (f : G →* G') (v : OrbifoldGeneratingVector G σ) (i : Fin σ.genus) :
    (v.map f).b i = f (v.b i) := by simp [map_def]

@[simp, grind =] lemma map_c (f : G →* G') (v : OrbifoldGeneratingVector G σ)
    (j : Fin σ.branchPeriods.length) : (v.map f).c j = f (v.c j) := by simp [map_def]

@[simp, grind =] lemma map_p (f : G →* G') (v : OrbifoldGeneratingVector G σ) (k : Fin σ.numCusps) :
    (v.map f).p k = f (v.p k) := by simp [map_def]

@[simp] theorem map_id (v : OrbifoldGeneratingVector G σ) : v.map (MonoidHom.id G) = v := by
  ext <;> simp

theorem map_comp (g : G' →* G'') (f : G →* G') (v : OrbifoldGeneratingVector G σ) :
    v.map (g.comp f) = (v.map f).map g := by ext <;> simp

@[simp] lemma generatorSet_map (f : G →* G') (v : OrbifoldGeneratingVector G σ) :
    (v.map f).generatorSet = f '' v.generatorSet := by
  ext y; simp only [mem_generatorSet_iff, Set.mem_image, map_a, map_b, map_c, map_p]
  constructor
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩)
    exacts [⟨v.a i, Or.inl ⟨i, rfl⟩, rfl⟩, ⟨v.b i, Or.inr (Or.inl ⟨i, rfl⟩), rfl⟩,
      ⟨v.c j, Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)), rfl⟩,
      ⟨v.p k, Or.inr (Or.inr (Or.inr ⟨k, rfl⟩)), rfl⟩]
  · rintro ⟨x, (⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩), rfl⟩
    exacts [Or.inl ⟨i, rfl⟩, Or.inr (Or.inl ⟨i, rfl⟩), Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)),
      Or.inr (Or.inr (Or.inr ⟨k, rfl⟩))]

@[simp] lemma map_hyperbolicProd (f : G →* G') (v : OrbifoldGeneratingVector G σ) :
    (v.map f).hyperbolicProd = f v.hyperbolicProd := by
  rw [hyperbolicProd_def, hyperbolicProd_def, map_list_prod, List.map_ofFn]
  congr 2; ext i; exact (map_commutatorElement f (v.a i) (v.b i)).symm

@[simp] lemma map_branchProd (f : G →* G') (v : OrbifoldGeneratingVector G σ) :
    (v.map f).branchProd = f v.branchProd := by
  rw [branchProd_def, branchProd_def, map_list_prod, List.map_ofFn]; congr 2

@[simp] lemma map_cuspProd (f : G →* G') (v : OrbifoldGeneratingVector G σ) :
    (v.map f).cuspProd = f v.cuspProd := by
  rw [cuspProd_def, cuspProd_def, map_list_prod, List.map_ofFn]; congr 2

@[simp] lemma map_longProd (f : G →* G') (v : OrbifoldGeneratingVector G σ) :
    (v.map f).longProd = f v.longProd := by
  rw [longProd_def, longProd_def, map_mul, map_mul, map_hyperbolicProd, map_branchProd,
    map_cuspProd]

lemma SatisfiesRel.map {v : OrbifoldGeneratingVector G σ} (hv : v.SatisfiesRel) (f : G →* G') :
    (v.map f).SatisfiesRel :=
  ⟨fun j ↦ by rw [map_c, ← map_pow, hv.1 j, map_one], by rw [map_longProd, hv.2, map_one]⟩

/-- Equivalence on `OrbifoldGeneratingVector` induced by a group isomorphism $e : G \simeq^* G'$. -/
def mapEquiv (e : G ≃* G') : OrbifoldGeneratingVector G σ ≃ OrbifoldGeneratingVector G' σ where
  toFun := map e.toMonoidHom
  invFun := map e.symm.toMonoidHom
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

@[simp, grind =] lemma mapEquiv_apply (e : G ≃* G') (v : OrbifoldGeneratingVector G σ) :
    mapEquiv e v = v.map e.toMonoidHom := (rfl)

@[simp, grind =] lemma mapEquiv_symm_apply (e : G ≃* G') (v : OrbifoldGeneratingVector G' σ) :
    (mapEquiv e).symm v = v.map e.symm.toMonoidHom := (rfl)

@[grind =] theorem isGeneratingVector_mapEquiv_iff (e : G ≃* G')
    (v : OrbifoldGeneratingVector G σ) :
    (mapEquiv e v).IsGeneratingVector ↔ v.IsGeneratingVector := by
  simp only [isGeneratingVector_iff, preservesBranchOrders_iff, generatesGroup_iff, mapEquiv_apply,
    map_c, orderOf_injective e.toMonoidHom e.injective, map_longProd,
    map_eq_one_iff e.toMonoidHom e.injective, generatorSet_map, ← MonoidHom.map_closure]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
  · apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
    rw [h, Subgroup.map_top_of_surjective _ e.surjective]
  · rw [h, Subgroup.map_top_of_surjective _ e.surjective]

end GroupAPI

end OrbifoldGeneratingVector

end GeneratingVectors

/-! ### 4. Presented Orbifold Surface Groups and Universal Property -/

section PresentedOrbifoldGroup

open scoped commutatorElement

namespace RiemannSurfaceSignature

/-- Formal generator alphabet $\{1,\dots,g\} \sqcup \{1,\dots,g\} \sqcup \{1,\dots,r\} \sqcup
\{1,\dots,p\}$. -/
abbrev Gen (σ : RiemannSurfaceSignature) : Type :=
  Fin σ.genus ⊕ Fin σ.genus ⊕ Fin σ.branchPeriods.length ⊕ Fin σ.numCusps

end RiemannSurfaceSignature

namespace OrbifoldGeneratingVector

/-- Evaluation map `σ.Gen → H` assigning handle, elliptic, and cusp generators from `v`. -/
def evalGen {H : Type*} {σ : RiemannSurfaceSignature} (v : OrbifoldGeneratingVector H σ) :
    σ.Gen → H := Sum.elim v.a (Sum.elim v.b (Sum.elim v.c v.p))

lemma evalGen_def {H : Type*} {σ : RiemannSurfaceSignature} (v : OrbifoldGeneratingVector H σ) :
    v.evalGen = Sum.elim v.a (Sum.elim v.b (Sum.elim v.c v.p)) := (rfl)

end OrbifoldGeneratingVector

namespace RiemannSurfaceSignature

/-- Canonical free-group generating vector in `FreeGroup σ.Gen`. -/
def freeVector (σ : RiemannSurfaceSignature) : OrbifoldGeneratingVector (FreeGroup σ.Gen) σ where
  a i := FreeGroup.of (Sum.inl i)
  b i := FreeGroup.of (Sum.inr (Sum.inl i))
  c j := FreeGroup.of (Sum.inr (Sum.inr (Sum.inl j)))
  p k := FreeGroup.of (Sum.inr (Sum.inr (Sum.inr k)))

lemma freeVector_def (σ : RiemannSurfaceSignature) :
    σ.freeVector = ⟨fun i ↦ FreeGroup.of (Sum.inl i),
      fun i ↦ FreeGroup.of (Sum.inr (Sum.inl i)),
      fun j ↦ FreeGroup.of (Sum.inr (Sum.inr (Sum.inl j))),
      fun k ↦ FreeGroup.of (Sum.inr (Sum.inr (Sum.inr k)))⟩ := (rfl)

/-- Defining relator set $\{P_{\mathrm{long}}(v_{\mathrm{free}})\} \cup
\{c_{\mathrm{free}, j}^{m_j}\}_j$ in `FreeGroup σ.Gen`. -/
def relatorSet (σ : RiemannSurfaceSignature) : Set (FreeGroup σ.Gen) :=
  {σ.freeVector.longProd} ∪
    Set.range (fun j : Fin σ.branchPeriods.length ↦ (σ.freeVector.c j) ^ (σ.branchPeriods.get j))

lemma relatorSet_def (σ : RiemannSurfaceSignature) :
    σ.relatorSet = {σ.freeVector.longProd} ∪
      Set.range (fun j : Fin σ.branchPeriods.length ↦
        (σ.freeVector.c j) ^ (σ.branchPeriods.get j)) := (rfl)

@[simp, grind =] lemma mem_relatorSet_iff (σ : RiemannSurfaceSignature) (r : FreeGroup σ.Gen) :
    r ∈ σ.relatorSet ↔ r = σ.freeVector.longProd ∨
      ∃ j : Fin σ.branchPeriods.length, (σ.freeVector.c j) ^ (σ.branchPeriods.get j) = r := by
  simp [relatorSet_def]

theorem finite_relatorSet (σ : RiemannSurfaceSignature) : σ.relatorSet.Finite :=
  (Set.finite_singleton _).union (Set.finite_range _)

end RiemannSurfaceSignature

/-- Finitely presented orbifold surface fundamental group $\Gamma(\sigma)$ of signature $\sigma$. -/
abbrev OrbifoldSurfaceGroup (σ : RiemannSurfaceSignature) : Type := PresentedGroup σ.relatorSet

namespace OrbifoldSurfaceGroup

/-- `OrbifoldSurfaceGroup σ` is finitely presented. -/
instance instIsFinitelyPresented (σ : RiemannSurfaceSignature) :
    Group.IsFinitelyPresented (OrbifoldSurfaceGroup σ) := by
  have : Finite σ.relatorSet := σ.finite_relatorSet.to_subtype; infer_instance

/-- Canonical generating vector in `OrbifoldSurfaceGroup σ`. -/
def canonicalVector (σ : RiemannSurfaceSignature) :
    OrbifoldGeneratingVector (OrbifoldSurfaceGroup σ) σ :=
  σ.freeVector.map (PresentedGroup.mk σ.relatorSet)

lemma canonicalVector_def (σ : RiemannSurfaceSignature) :
    canonicalVector σ = σ.freeVector.map (PresentedGroup.mk σ.relatorSet) := (rfl)

@[grind =] lemma canonicalVector_a (σ : RiemannSurfaceSignature) (i : Fin σ.genus) :
    (canonicalVector σ).a i = PresentedGroup.of (Sum.inl i) := by
  simp [canonicalVector_def, RiemannSurfaceSignature.freeVector_def]; rfl

@[grind =] lemma canonicalVector_b (σ : RiemannSurfaceSignature) (i : Fin σ.genus) :
    (canonicalVector σ).b i = PresentedGroup.of (Sum.inr (Sum.inl i)) := by
  simp [canonicalVector_def, RiemannSurfaceSignature.freeVector_def]; rfl

@[grind =] lemma canonicalVector_c (σ : RiemannSurfaceSignature)
    (j : Fin σ.branchPeriods.length) :
    (canonicalVector σ).c j = PresentedGroup.of (Sum.inr (Sum.inr (Sum.inl j))) := by
  simp [canonicalVector_def, RiemannSurfaceSignature.freeVector_def]; rfl

@[grind =] lemma canonicalVector_p (σ : RiemannSurfaceSignature) (k : Fin σ.numCusps) :
    (canonicalVector σ).p k = PresentedGroup.of (Sum.inr (Sum.inr (Sum.inr k))) := by
  simp [canonicalVector_def, RiemannSurfaceSignature.freeVector_def]; rfl

theorem satisfiesRel_canonicalVector (σ : RiemannSurfaceSignature) :
    (canonicalVector σ).SatisfiesRel := by
  rw [canonicalVector_def, OrbifoldGeneratingVector.satisfiesRel_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [OrbifoldGeneratingVector.map_c, ← map_pow]
    exact PresentedGroup.one_of_mem ((σ.mem_relatorSet_iff _).mpr (Or.inr ⟨j, rfl⟩))
  · rw [OrbifoldGeneratingVector.map_longProd]
    exact PresentedGroup.one_of_mem ((σ.mem_relatorSet_iff _).mpr (Or.inl rfl))

@[simp, grind =] theorem canonicalVector_c_pow (σ : RiemannSurfaceSignature)
    (j : Fin σ.branchPeriods.length) : ((canonicalVector σ).c j) ^ σ.branchPeriods[j.val] = 1 :=
  (satisfiesRel_canonicalVector σ).1 j

@[simp, grind =] theorem canonicalVector_longProd (σ : RiemannSurfaceSignature) :
    (canonicalVector σ).longProd = 1 := (satisfiesRel_canonicalVector σ).2

theorem generatesGroup_canonicalVector (σ : RiemannSurfaceSignature) :
    (canonicalVector σ).GeneratesGroup := by
  rw [OrbifoldGeneratingVector.generatesGroup_iff, eq_top_iff,
    ← PresentedGroup.closure_range_of σ.relatorSet]
  refine Subgroup.closure_mono ?_; rintro _ ⟨s, rfl⟩
  rw [OrbifoldGeneratingVector.mem_generatorSet_iff]
  rcases s with i | i | j | k
  · exact Or.inl ⟨i, canonicalVector_a σ i⟩
  · exact Or.inr (Or.inl ⟨i, canonicalVector_b σ i⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, canonicalVector_c σ j⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, canonicalVector_p σ k⟩))

lemma freeGroupLift_relatorSet_eq_one {G : Type*} [Group G] {σ : RiemannSurfaceSignature}
    {v : OrbifoldGeneratingVector G σ} (hv : v.SatisfiesRel) :
    ∀ r ∈ σ.relatorSet, FreeGroup.lift v.evalGen r = 1 := by
  have hmap : σ.freeVector.map (FreeGroup.lift v.evalGen) = v := by
    ext <;> simp [RiemannSurfaceSignature.freeVector_def, OrbifoldGeneratingVector.evalGen_def]
  intro r hr; rcases (σ.mem_relatorSet_iff r).mp hr with rfl | ⟨j, rfl⟩
  · rw [← OrbifoldGeneratingVector.map_longProd, hmap, hv.2]
  · rw [map_pow, ← OrbifoldGeneratingVector.map_c, hmap, hv.1 j]

/-- Universal lifting homomorphism `OrbifoldSurfaceGroup σ →* G` induced by a relation-satisfying
vector `v : OrbifoldGeneratingVector G σ`. -/
def lift {G : Type*} [Group G] {σ : RiemannSurfaceSignature}
    (v : OrbifoldGeneratingVector G σ) (hv : v.SatisfiesRel) : OrbifoldSurfaceGroup σ →* G :=
  PresentedGroup.toGroup (freeGroupLift_relatorSet_eq_one hv)

lemma lift_def {G : Type*} [Group G] {σ : RiemannSurfaceSignature}
    (v : OrbifoldGeneratingVector G σ) (hv : v.SatisfiesRel) :
    lift v hv = PresentedGroup.toGroup (freeGroupLift_relatorSet_eq_one hv) := (rfl)

@[simp, grind =] theorem lift_canonicalVector_a {G : Type*} [Group G] {σ : RiemannSurfaceSignature}
    (v : OrbifoldGeneratingVector G σ) (hv : v.SatisfiesRel) (i : Fin σ.genus) :
    lift v hv ((canonicalVector σ).a i) = v.a i := by
  rw [lift_def, canonicalVector_a, PresentedGroup.toGroup.of]
  simp [OrbifoldGeneratingVector.evalGen_def]

@[simp, grind =] theorem lift_canonicalVector_b {G : Type*} [Group G] {σ : RiemannSurfaceSignature}
    (v : OrbifoldGeneratingVector G σ) (hv : v.SatisfiesRel) (i : Fin σ.genus) :
    lift v hv ((canonicalVector σ).b i) = v.b i := by
  rw [lift_def, canonicalVector_b, PresentedGroup.toGroup.of]
  simp [OrbifoldGeneratingVector.evalGen_def]

@[simp, grind =] theorem lift_canonicalVector_c {G : Type*} [Group G] {σ : RiemannSurfaceSignature}
    (v : OrbifoldGeneratingVector G σ) (hv : v.SatisfiesRel) (j : Fin σ.branchPeriods.length) :
    lift v hv ((canonicalVector σ).c j) = v.c j := by
  rw [lift_def, canonicalVector_c, PresentedGroup.toGroup.of]
  simp [OrbifoldGeneratingVector.evalGen_def]

@[simp, grind =] theorem lift_canonicalVector_p {G : Type*} [Group G] {σ : RiemannSurfaceSignature}
    (v : OrbifoldGeneratingVector G σ) (hv : v.SatisfiesRel) (k : Fin σ.numCusps) :
    lift v hv ((canonicalVector σ).p k) = v.p k := by
  rw [lift_def, canonicalVector_p, PresentedGroup.toGroup.of]
  simp [OrbifoldGeneratingVector.evalGen_def]

@[simp, grind =] theorem map_lift_canonicalVector {G : Type*} [Group G]
    {σ : RiemannSurfaceSignature} (v : OrbifoldGeneratingVector G σ) (hv : v.SatisfiesRel) :
    (canonicalVector σ).map (lift v hv) = v := by ext <;> simp

@[ext] theorem hom_ext {M : Type*} [Monoid M] {σ : RiemannSurfaceSignature}
    {f g : OrbifoldSurfaceGroup σ →* M}
    (ha : ∀ i, f ((canonicalVector σ).a i) = g ((canonicalVector σ).a i))
    (hb : ∀ i, f ((canonicalVector σ).b i) = g ((canonicalVector σ).b i))
    (hc : ∀ j, f ((canonicalVector σ).c j) = g ((canonicalVector σ).c j))
    (hp : ∀ k, f ((canonicalVector σ).p k) = g ((canonicalVector σ).p k)) : f = g := by
  refine MonoidHom.eq_of_eqOn_dense (generatesGroup_canonicalVector σ) fun x hx ↦ ?_
  rw [OrbifoldGeneratingVector.mem_generatorSet_iff] at hx
  rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
  exacts [ha i, hb i, hc j, hp k]

/-- Universal bijection between homomorphisms `OrbifoldSurfaceGroup σ →* G` and
relation-satisfying `OrbifoldGeneratingVector G σ`. -/
def homEquiv (G : Type*) [Group G] (σ : RiemannSurfaceSignature) :
    (OrbifoldSurfaceGroup σ →* G) ≃ { v : OrbifoldGeneratingVector G σ // v.SatisfiesRel } where
  toFun f := ⟨(canonicalVector σ).map f, (satisfiesRel_canonicalVector σ).map f⟩
  invFun v := lift v.val v.property
  left_inv f := by ext <;> simp
  right_inv v := Subtype.ext (map_lift_canonicalVector v.val v.property)

@[simp, grind =] lemma homEquiv_apply_coe {G : Type*} [Group G] {σ : RiemannSurfaceSignature}
    (f : OrbifoldSurfaceGroup σ →* G) :
    ((homEquiv G σ f) : OrbifoldGeneratingVector G σ) = (canonicalVector σ).map f := (rfl)

@[simp, grind =] lemma homEquiv_symm_apply {G : Type*} [Group G] {σ : RiemannSurfaceSignature}
    (v : { v : OrbifoldGeneratingVector G σ // v.SatisfiesRel }) :
    (homEquiv G σ).symm v = lift v.val v.property := (rfl)

private lemma cuspProd_eq_one_of_numCusps_eq_zero {G : Type*} [Group G]
    {σ : RiemannSurfaceSignature} (h : σ.numCusps = 0) (v : OrbifoldGeneratingVector G σ) :
    v.cuspProd = 1 := by
  rw [OrbifoldGeneratingVector.cuspProd_def]
  have heq : List.ofFn v.p = [] := List.ofFn_eq_nil_iff.mpr h
  rw [heq, List.prod_nil]

private lemma branchProd_eq_one_of_branchPeriods_eq_nil {G : Type*} [Group G]
    {σ : RiemannSurfaceSignature} (h : σ.branchPeriods = []) (v : OrbifoldGeneratingVector G σ) :
    v.branchProd = 1 := by
  rw [OrbifoldGeneratingVector.branchProd_def]
  have heq : List.ofFn v.c = [] := List.ofFn_eq_nil_iff.mpr (by rw [h, List.length_nil])
  rw [heq, List.prod_nil]

private lemma list_ofFn_cast {α : Type*} {m n : ℕ} (h : m = n) (f : Fin n → α) :
    List.ofFn (fun i : Fin m ↦ f (i.cast h)) = List.ofFn f := by subst h; rfl

private lemma list_get_cast {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂) (j : Fin l₂.length) :
    l₁.get (j.cast (congrArg List.length hl.symm)) = l₂.get j := by subst hl; rfl

private lemma list_get_cast' {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂) (j : Fin l₁.length) :
    l₂.get (j.cast (congrArg List.length hl)) = l₁.get j := by subst hl; rfl

private def fuchsianFwdVec {σ : RiemannSurfaceSignature} (h : σ.numCusps = 0) :
    OrbifoldGeneratingVector σ.toFuchsianSignature.CocompactGroup σ :=
  let hg := σ.orbitGenus_toFuchsianSignature
  let hl : σ.toFuchsianSignature.branchPeriods.length = σ.branchPeriods.length :=
    congrArg List.length σ.branchPeriods_toFuchsianSignature
  ⟨fun i ↦ σ.toFuchsianSignature.canonicalVector.a (i.cast hg.symm),
    fun i ↦ σ.toFuchsianSignature.canonicalVector.b (i.cast hg.symm),
    fun j ↦ σ.toFuchsianSignature.canonicalVector.c (j.cast hl.symm),
    fun k ↦ Fin.elim0 (h ▸ k)⟩

private lemma fuchsianFwdVec_rel {σ : RiemannSurfaceSignature} (h : σ.numCusps = 0) :
    (fuchsianFwdVec h).SatisfiesRel := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [fuchsianFwdVec, OrbifoldGeneratingVector.mk_c,
      ← list_get_cast σ.branchPeriods_toFuchsianSignature j]
    exact σ.toFuchsianSignature.canonicalVector_c_pow _
  · rw [OrbifoldGeneratingVector.longProd_def, cuspProd_eq_one_of_numCusps_eq_zero h, mul_one,
      OrbifoldGeneratingVector.hyperbolicProd_def, OrbifoldGeneratingVector.branchProd_def,
      fuchsianFwdVec]
    dsimp only
    rw [list_ofFn_cast σ.orbitGenus_toFuchsianSignature.symm (fun i ↦
        ⁅σ.toFuchsianSignature.canonicalVector.a i, σ.toFuchsianSignature.canonicalVector.b i⁆),
      list_ofFn_cast (congrArg List.length σ.branchPeriods_toFuchsianSignature).symm
        σ.toFuchsianSignature.canonicalVector.c,
      ← FuchsianGeneratingVector.hyperbolicProd_def, ← FuchsianGeneratingVector.branchProd_def,
      ← FuchsianGeneratingVector.longProd_def]
    exact σ.toFuchsianSignature.canonicalVector_longProd

private def fuchsianBwdVec (σ : RiemannSurfaceSignature) :
    FuchsianGeneratingVector (OrbifoldSurfaceGroup σ) σ.toFuchsianSignature :=
  let hg := σ.orbitGenus_toFuchsianSignature
  let hl : σ.toFuchsianSignature.branchPeriods.length = σ.branchPeriods.length :=
    congrArg List.length σ.branchPeriods_toFuchsianSignature
  ⟨fun i ↦ (canonicalVector σ).a (i.cast hg), fun i ↦ (canonicalVector σ).b (i.cast hg),
    fun j ↦ (canonicalVector σ).c (j.cast hl)⟩

private lemma fuchsianBwdVec_rel {σ : RiemannSurfaceSignature} (h : σ.numCusps = 0) :
    (fuchsianBwdVec σ).SatisfiesRel := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [fuchsianBwdVec, FuchsianGeneratingVector.mk_c,
      ← list_get_cast' σ.branchPeriods_toFuchsianSignature j, List.get_eq_getElem]
    exact canonicalVector_c_pow σ _
  · rw [FuchsianGeneratingVector.longProd_def, FuchsianGeneratingVector.hyperbolicProd_def,
      FuchsianGeneratingVector.branchProd_def, fuchsianBwdVec]
    dsimp only
    rw [list_ofFn_cast σ.orbitGenus_toFuchsianSignature
        (fun i ↦ ⁅(canonicalVector σ).a i, (canonicalVector σ).b i⁆),
      list_ofFn_cast (congrArg List.length σ.branchPeriods_toFuchsianSignature)
        (canonicalVector σ).c,
      ← OrbifoldGeneratingVector.hyperbolicProd_def, ← OrbifoldGeneratingVector.branchProd_def]
    have hlong := canonicalVector_longProd σ
    rwa [OrbifoldGeneratingVector.longProd_def, cuspProd_eq_one_of_numCusps_eq_zero h, mul_one]
      at hlong

/-- Canonical group isomorphism between `OrbifoldSurfaceGroup σ` (with `σ.numCusps = 0`) and
the cocompact Fuchsian group `σ.toFuchsianSignature.CocompactGroup`. -/
def equivFuchsianCocompact {σ : RiemannSurfaceSignature} (h : σ.numCusps = 0) :
    OrbifoldSurfaceGroup σ ≃* σ.toFuchsianSignature.CocompactGroup :=
  MonoidHom.toMulEquiv (lift (fuchsianFwdVec h) (fuchsianFwdVec_rel h))
    (FuchsianSignature.CocompactGroup.lift (fuchsianBwdVec σ) (fuchsianBwdVec_rel h))
    (hom_ext (fun i ↦ by simp [fuchsianFwdVec, fuchsianBwdVec])
      (fun i ↦ by simp [fuchsianFwdVec, fuchsianBwdVec])
      (fun j ↦ by simp [fuchsianFwdVec, fuchsianBwdVec]) (fun k ↦ Fin.elim0 (h ▸ k)))
    (FuchsianSignature.CocompactGroup.hom_ext
      (fun i ↦ by simp [fuchsianFwdVec, fuchsianBwdVec])
      (fun i ↦ by simp [fuchsianFwdVec, fuchsianBwdVec])
      (fun j ↦ by simp [fuchsianFwdVec, fuchsianBwdVec]))

@[simp, grind =] lemma equivFuchsianCocompact_a {σ : RiemannSurfaceSignature} (h : σ.numCusps = 0)
    (i : Fin σ.genus) :
    equivFuchsianCocompact h ((canonicalVector σ).a i) =
      σ.toFuchsianSignature.canonicalVector.a (i.cast σ.orbitGenus_toFuchsianSignature.symm) := by
  simp [equivFuchsianCocompact, fuchsianFwdVec]

@[simp, grind =] lemma equivFuchsianCocompact_b {σ : RiemannSurfaceSignature} (h : σ.numCusps = 0)
    (i : Fin σ.genus) :
    equivFuchsianCocompact h ((canonicalVector σ).b i) =
      σ.toFuchsianSignature.canonicalVector.b (i.cast σ.orbitGenus_toFuchsianSignature.symm) := by
  simp [equivFuchsianCocompact, fuchsianFwdVec]

@[simp, grind =] lemma equivFuchsianCocompact_c {σ : RiemannSurfaceSignature} (h : σ.numCusps = 0)
    (j : Fin σ.branchPeriods.length) :
    equivFuchsianCocompact h ((canonicalVector σ).c j) =
      σ.toFuchsianSignature.canonicalVector.c
        (j.cast (congrArg List.length σ.branchPeriods_toFuchsianSignature).symm) := by
  simp [equivFuchsianCocompact, fuchsianFwdVec]

@[simp, grind =] lemma equivFuchsianCocompact_symm_a {σ : RiemannSurfaceSignature}
    (h : σ.numCusps = 0) (i : Fin σ.toFuchsianSignature.orbitGenus) :
    (equivFuchsianCocompact h).symm (σ.toFuchsianSignature.canonicalVector.a i) =
      (canonicalVector σ).a (i.cast σ.orbitGenus_toFuchsianSignature) := by
  simp [equivFuchsianCocompact, fuchsianBwdVec]

@[simp, grind =] lemma equivFuchsianCocompact_symm_b {σ : RiemannSurfaceSignature}
    (h : σ.numCusps = 0) (i : Fin σ.toFuchsianSignature.orbitGenus) :
    (equivFuchsianCocompact h).symm (σ.toFuchsianSignature.canonicalVector.b i) =
      (canonicalVector σ).b (i.cast σ.orbitGenus_toFuchsianSignature) := by
  simp [equivFuchsianCocompact, fuchsianBwdVec]

@[simp, grind =] lemma equivFuchsianCocompact_symm_c {σ : RiemannSurfaceSignature}
    (h : σ.numCusps = 0) (j : Fin σ.toFuchsianSignature.branchPeriods.length) :
    (equivFuchsianCocompact h).symm (σ.toFuchsianSignature.canonicalVector.c j) =
      (canonicalVector σ).c
        (j.cast (congrArg List.length σ.branchPeriods_toFuchsianSignature)) := by
  simp [equivFuchsianCocompact, fuchsianBwdVec]

private lemma hyperbolicProd_eq_surfaceCommutatorProd {G : Type*} [Group G]
    {σ : RiemannSurfaceSignature} (v : OrbifoldGeneratingVector G σ) :
    v.hyperbolicProd = PaperLib.PresentedGroup.surfaceCommutatorProd v.a v.b := by
  rw [OrbifoldGeneratingVector.hyperbolicProd_def,
    PaperLib.PresentedGroup.surfaceCommutatorProd_def]
  congr 1

/-- Canonical group isomorphism between `OrbifoldSurfaceGroup σ` (with `σ.branchPeriods = []`) and
`PaperLib.PresentedGroup.PuncturedSurfaceGroup σ.genus σ.numCusps 0`. -/
def equivPuncturedSurface {σ : RiemannSurfaceSignature} (h : σ.branchPeriods = []) :
    OrbifoldSurfaceGroup σ ≃*
      PaperLib.PresentedGroup.PuncturedSurfaceGroup σ.genus σ.numCusps 0 :=
  let vFwd :
      OrbifoldGeneratingVector
        (PaperLib.PresentedGroup.PuncturedSurfaceGroup σ.genus σ.numCusps 0) σ :=
    ⟨PaperLib.PresentedGroup.PuncturedSurfaceGroup.aGen σ.genus σ.numCusps 0,
      PaperLib.PresentedGroup.PuncturedSurfaceGroup.bGen σ.genus σ.numCusps 0,
      fun j ↦ Fin.elim0 (by rw [h, List.length_nil] at j; exact j),
      PaperLib.PresentedGroup.PuncturedSurfaceGroup.sigmaGen σ.genus σ.numCusps 0⟩
  let hvFwd : vFwd.SatisfiesRel := by
    refine ⟨fun j ↦ Fin.elim0 (by rw [h, List.length_nil] at j; exact j), ?_⟩
    rw [OrbifoldGeneratingVector.longProd_def, branchProd_eq_one_of_branchPeriods_eq_nil h, mul_one,
      hyperbolicProd_eq_surfaceCommutatorProd, OrbifoldGeneratingVector.cuspProd_def,
      ← PaperLib.PresentedGroup.orderedTupleProd_def]
    have hrel := PaperLib.PresentedGroup.PuncturedSurfaceGroup.satisfiesSurfaceRelation_generators
      σ.genus σ.numCusps 0
    rwa [PaperLib.PresentedGroup.satisfiesSurfaceRelation_iff,
      PaperLib.PresentedGroup.surfaceRelationLHS_def,
      PaperLib.PresentedGroup.orderedTupleProd_zero, mul_one] at hrel
  let hBwd :
      PaperLib.PresentedGroup.SatisfiesSurfaceRelation (canonicalVector σ).a (canonicalVector σ).b
        (canonicalVector σ).p (fun k ↦ Fin.elim0 k) := by
    rw [PaperLib.PresentedGroup.satisfiesSurfaceRelation_iff,
      PaperLib.PresentedGroup.surfaceRelationLHS_def,
      PaperLib.PresentedGroup.orderedTupleProd_zero, mul_one,
      ← hyperbolicProd_eq_surfaceCommutatorProd,
      PaperLib.PresentedGroup.orderedTupleProd_def, ← OrbifoldGeneratingVector.cuspProd_def]
    have hlong := canonicalVector_longProd σ
    rwa [OrbifoldGeneratingVector.longProd_def, branchProd_eq_one_of_branchPeriods_eq_nil h,
      mul_one] at hlong
  MonoidHom.toMulEquiv (lift vFwd hvFwd)
    (PaperLib.PresentedGroup.PuncturedSurfaceGroup.lift (canonicalVector σ).a (canonicalVector σ).b
      (canonicalVector σ).p (fun k ↦ Fin.elim0 k) hBwd)
    (hom_ext (fun _ ↦ by simp [vFwd]) (fun _ ↦ by simp [vFwd])
      (fun j ↦ Fin.elim0 (by rw [h, List.length_nil] at j; exact j))
      (fun _ ↦ by simp [vFwd]))
    (PaperLib.PresentedGroup.PuncturedSurfaceGroup.hom_ext
      (fun _ ↦ by simp [vFwd]) (fun _ ↦ by simp [vFwd])
      (fun _ ↦ by simp [vFwd]) (fun k ↦ Fin.elim0 k))

@[simp, grind =] lemma equivPuncturedSurface_a {σ : RiemannSurfaceSignature}
    (h : σ.branchPeriods = []) (i : Fin σ.genus) :
    equivPuncturedSurface h ((canonicalVector σ).a i) =
      PaperLib.PresentedGroup.PuncturedSurfaceGroup.aGen σ.genus σ.numCusps 0 i := by
  simp [equivPuncturedSurface]

@[simp, grind =] lemma equivPuncturedSurface_b {σ : RiemannSurfaceSignature}
    (h : σ.branchPeriods = []) (i : Fin σ.genus) :
    equivPuncturedSurface h ((canonicalVector σ).b i) =
      PaperLib.PresentedGroup.PuncturedSurfaceGroup.bGen σ.genus σ.numCusps 0 i := by
  simp [equivPuncturedSurface]

@[simp, grind =] lemma equivPuncturedSurface_p {σ : RiemannSurfaceSignature}
    (h : σ.branchPeriods = []) (k : Fin σ.numCusps) :
    equivPuncturedSurface h ((canonicalVector σ).p k) =
      PaperLib.PresentedGroup.PuncturedSurfaceGroup.sigmaGen σ.genus σ.numCusps 0 k := by
  simp [equivPuncturedSurface]

@[simp, grind =] lemma equivPuncturedSurface_symm_aGen {σ : RiemannSurfaceSignature}
    (h : σ.branchPeriods = []) (i : Fin σ.genus) :
    (equivPuncturedSurface h).symm
      (PaperLib.PresentedGroup.PuncturedSurfaceGroup.aGen σ.genus σ.numCusps 0 i) =
        (canonicalVector σ).a i := by simp [equivPuncturedSurface]

@[simp, grind =] lemma equivPuncturedSurface_symm_bGen {σ : RiemannSurfaceSignature}
    (h : σ.branchPeriods = []) (i : Fin σ.genus) :
    (equivPuncturedSurface h).symm
      (PaperLib.PresentedGroup.PuncturedSurfaceGroup.bGen σ.genus σ.numCusps 0 i) =
        (canonicalVector σ).b i := by simp [equivPuncturedSurface]

@[simp, grind =] lemma equivPuncturedSurface_symm_sigmaGen {σ : RiemannSurfaceSignature}
    (h : σ.branchPeriods = []) (k : Fin σ.numCusps) :
    (equivPuncturedSurface h).symm
      (PaperLib.PresentedGroup.PuncturedSurfaceGroup.sigmaGen σ.genus σ.numCusps 0 k) =
        (canonicalVector σ).p k := by simp [equivPuncturedSurface]

end OrbifoldSurfaceGroup

end PresentedOrbifoldGroup

/-! ### 5. Riemann--Roch Dimension Formula for Orbifold $k$-Differentials -/

section HolomorphicDifferentials

/-- Riemann--Roch dimension of holomorphic orbifold $k$-differentials on signature $\sigma$. -/
def holomorphicDiffDim (σ : RiemannSurfaceSignature) (k : ℤ) : ℤ :=
  if 1 < k then
    (2 * k - 1) * ((σ.genus : ℤ) - 1) +
      (σ.branchPeriods.map
        (fun m ↦ ⌊(k : ℚ) * FuchsianSignature.ramificationDefect m⌋)).sum +
      (k - 1) * (σ.numCusps : ℤ)
  else if k = 1 then (σ.genus : ℤ) else if k = 0 then 1 else 0

lemma holomorphicDiffDim_def (σ : RiemannSurfaceSignature) (k : ℤ) :
    holomorphicDiffDim σ k =
      if 1 < k then
        (2 * k - 1) * ((σ.genus : ℤ) - 1) +
          (σ.branchPeriods.map
            (fun m ↦ ⌊(k : ℚ) * FuchsianSignature.ramificationDefect m⌋)).sum +
          (k - 1) * (σ.numCusps : ℤ)
      else if k = 1 then (σ.genus : ℤ) else if k = 0 then 1 else 0 := (rfl)

theorem holomorphicDiffDim_of_one_lt (σ : RiemannSurfaceSignature) {k : ℤ} (hk : 1 < k) :
    holomorphicDiffDim σ k = (2 * k - 1) * ((σ.genus : ℤ) - 1) +
      (σ.branchPeriods.map
        (fun m ↦ ⌊(k : ℚ) * FuchsianSignature.ramificationDefect m⌋)).sum +
      (k - 1) * (σ.numCusps : ℤ) := by
  rw [holomorphicDiffDim_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

@[simp, grind =] theorem holomorphicDiffDim_one (σ : RiemannSurfaceSignature) :
    holomorphicDiffDim σ 1 = (σ.genus : ℤ) := by simp [holomorphicDiffDim_def]

@[simp, grind =] theorem holomorphicDiffDim_zero (σ : RiemannSurfaceSignature) :
    holomorphicDiffDim σ 0 = 1 := by simp [holomorphicDiffDim_def]

theorem holomorphicDiffDim_of_lt_zero (σ : RiemannSurfaceSignature) {k : ℤ} (hk : k < 0) :
    holomorphicDiffDim σ k = 0 := by
  have h1 : ¬ (1 < k) := by omega
  have h2 : k ≠ 1 := by omega
  have h3 : k ≠ 0 := by omega
  simp [holomorphicDiffDim_def, h1, h2, h3]

/-- Dimension formula $3g - 3 + r + p$ for orbifold quadratic differentials ($k = 2$). -/
theorem holomorphicDiffDim_two {σ : RiemannSurfaceSignature} (h : ∀ m ∈ σ.branchPeriods, 2 ≤ m) :
    holomorphicDiffDim σ 2 =
      3 * (σ.genus : ℤ) - 3 + (σ.branchPeriods.length : ℤ) + (σ.numCusps : ℤ) := by
  rw [holomorphicDiffDim_of_one_lt σ (by omega)]
  have hmap : σ.branchPeriods.map
      (fun m ↦ ⌊((2 : ℤ) : ℚ) * FuchsianSignature.ramificationDefect m⌋) =
      σ.branchPeriods.map (fun _ ↦ (1 : ℤ)) := by
    refine List.map_congr_left fun m hm ↦ ?_
    rw [Int.floor_eq_iff]
    have hge := FuchsianSignature.one_div_two_le_ramificationDefect (h m hm)
    have hlt :=
      FuchsianSignature.ramificationDefect_lt_one (lt_of_lt_of_le (by decide : 0 < 2) (h m hm))
    push_cast; constructor <;> linarith
  rw [hmap, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]; ring

private lemma sum_fuchsian_ramificationDefect_le_length (l : List ℕ) :
    (l.map FuchsianSignature.ramificationDefect).sum ≤ (l.length : ℚ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : FuchsianSignature.ramificationDefect a ≤ 1 := by
      rw [FuchsianSignature.ramificationDefect_eq_one_sub_one_div]
      have : (0 : ℚ) ≤ 1 / (a : ℚ) := by positivity
      linarith
    linarith

theorem holomorphicDiffDim_two_nonneg {σ : RiemannSurfaceSignature}
    (h : ∀ m ∈ σ.branchPeriods, 2 ≤ m) (hhyp : σ.IsHyperbolic) :
    0 ≤ holomorphicDiffDim σ 2 := by
  rw [holomorphicDiffDim_two h]
  rcases Nat.eq_zero_or_pos σ.genus with hg0 | hgpos
  · have hpos : 0 < σ.eulerMeasure := hhyp
    rw [RiemannSurfaceSignature.eulerMeasure_def, hg0, Nat.cast_zero, mul_zero, zero_sub] at hpos
    have hle := sum_fuchsian_ramificationDefect_le_length σ.branchPeriods
    have hq : (2 : ℚ) < (σ.numCusps : ℚ) + (σ.branchPeriods.length : ℚ) := by linarith
    have hn : 2 < σ.numCusps + σ.branchPeriods.length := by exact_mod_cast hq
    omega
  · omega

end HolomorphicDifferentials

/-! ### 6. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

namespace RiemannSurfaceSignature

/-- The Hurwitz orbifold signature $(0; [2, 3, 7]; 0)$. -/
def hurwitz : RiemannSurfaceSignature := ⟨0, [2, 3, 7], 0⟩

lemma hurwitz_def : hurwitz = ⟨0, [2, 3, 7], 0⟩ := (rfl)

/-- Ordering proof for the Hurwitz signature. -/
instance instIsOrderedHurwitz : hurwitz.IsOrdered := ⟨by decide, by decide⟩

@[simp, grind =] theorem orbifoldEulerChar_hurwitz : hurwitz.orbifoldEulerChar = -1 / 42 := by
  rw [orbifoldEulerChar_def, eulerMeasure_def, hurwitz_def]
  norm_num [FuchsianSignature.ramificationDefect_def]

theorem isHyperbolic_hurwitz : hurwitz.IsHyperbolic := by
  rw [isHyperbolic_iff_orbifoldEulerChar_lt_zero, orbifoldEulerChar_hurwitz]; norm_num

@[simp, grind =] theorem holomorphicDiffDim_hurwitz_two : holomorphicDiffDim hurwitz 2 = 0 := by
  rw [holomorphicDiffDim_two (by decide), hurwitz_def]; decide

/-- Hyperbolic orbifold signature $(2; [2, 3]; 1)$ with one cusp. -/
def genusTwoTwoThreeOne : RiemannSurfaceSignature := ⟨2, [2, 3], 1⟩

lemma genusTwoTwoThreeOne_def : genusTwoTwoThreeOne = ⟨2, [2, 3], 1⟩ := (rfl)

/-- Ordering proof for `(2; [2, 3]; 1)`. -/
instance instIsOrderedGenusTwoTwoThreeOne : genusTwoTwoThreeOne.IsOrdered :=
  ⟨by decide, by decide⟩

theorem isHyperbolic_genusTwoTwoThreeOne : genusTwoTwoThreeOne.IsHyperbolic := by
  rw [isHyperbolic_iff, eulerMeasure_def, genusTwoTwoThreeOne_def]
  norm_num [FuchsianSignature.ramificationDefect_def]

@[simp, grind =] theorem holomorphicDiffDim_genusTwoTwoThreeOne_two :
    holomorphicDiffDim genusTwoTwoThreeOne 2 = 6 := by
  rw [holomorphicDiffDim_two (by decide), genusTwoTwoThreeOne_def]; decide

/-- The teardrop orbifold signature $(0; [3]; 0)$, which is not hyperbolic. -/
def teardropThree : RiemannSurfaceSignature := ⟨0, [3], 0⟩

lemma teardropThree_def : teardropThree = ⟨0, [3], 0⟩ := (rfl)

/-- Ordering proof for the teardrop signature `(0; [3]; 0)`. -/
instance instIsOrderedTeardropThree : teardropThree.IsOrdered := ⟨by decide, by decide⟩

@[simp, grind =] theorem orbifoldEulerChar_teardropThree :
    teardropThree.orbifoldEulerChar = 4 / 3 := by
  rw [orbifoldEulerChar_def, eulerMeasure_def, teardropThree_def]
  norm_num [FuchsianSignature.ramificationDefect_def]

theorem not_isHyperbolic_teardropThree : ¬ teardropThree.IsHyperbolic := by
  rw [isHyperbolic_iff_orbifoldEulerChar_lt_zero, orbifoldEulerChar_teardropThree]; norm_num

end RiemannSurfaceSignature

namespace OrbifoldGeneratingVector

/-- Non-abelian generating vector of signature $(0; [2, 3, 5]; 0)$ in $A_5$. -/
def permFiveTwoThreeFiveVector :
    OrbifoldGeneratingVector FuchsianGeneratingVector.permFiveTwoThreeFiveSubgroup
      ⟨0, [2, 3, 5], 0⟩ where
  a := Fin.elim0
  b := Fin.elim0
  c := FuchsianGeneratingVector.permFiveTwoThreeFiveVector.c
  p := Fin.elim0

lemma permFiveTwoThreeFiveVector_def :
    permFiveTwoThreeFiveVector = ⟨Fin.elim0, Fin.elim0,
      FuchsianGeneratingVector.permFiveTwoThreeFiveVector.c, Fin.elim0⟩ := (rfl)

theorem isGeneratingVector_permFiveTwoThreeFiveVector :
    permFiveTwoThreeFiveVector.IsGeneratingVector := by
  have hbase := FuchsianGeneratingVector.isGeneratingVector_permFiveTwoThreeFiveVector
  refine ⟨fun j ↦ hbase.preservesBranchOrders j, ?_, ?_⟩
  · have hlong := hbase.longProd_eq_one
    rw [FuchsianGeneratingVector.longProd_def, FuchsianGeneratingVector.hyperbolicProd_def,
      FuchsianGeneratingVector.branchProd_def] at hlong
    rw [longProd_def, hyperbolicProd_def, branchProd_def, cuspProd_def,
      permFiveTwoThreeFiveVector_def]
    simpa using hlong
  · rw [generatesGroup_iff, eq_top_iff]
    have hgen : Subgroup.closure FuchsianGeneratingVector.permFiveTwoThreeFiveVector.generatorSet =
        ⊤ := hbase.generatesGroup
    rw [← hgen]; refine Subgroup.closure_mono fun x hx ↦ ?_
    rcases (FuchsianGeneratingVector.mem_generatorSet_iff _ x).mp hx with
      ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Fin.elim0 i
    · exact Fin.elim0 i
    · exact (mem_generatorSet_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))

/-- Non-abelian orbifold generating vector of cusped signature $(0; [2, 2, 3]; 1)$ in $S_3$. -/
def permThreeTwoTwoThreeCuspVector :
    OrbifoldGeneratingVector (Equiv.Perm (Fin 3)) ⟨0, [2, 2, 3], 1⟩ where
  a := Fin.elim0
  b := Fin.elim0
  c
    | ⟨0, _⟩ => Equiv.swap 0 1
    | ⟨1, _⟩ => Equiv.swap 0 1
    | ⟨2, _⟩ => Equiv.swap 0 2 * Equiv.swap 0 1
  p _ := (Equiv.swap 0 2 * Equiv.swap 0 1)⁻¹

lemma permThreeTwoTwoThreeCuspVector_def :
    permThreeTwoTwoThreeCuspVector =
      ⟨Fin.elim0, Fin.elim0, fun
        | ⟨0, _⟩ => Equiv.swap 0 1
        | ⟨1, _⟩ => Equiv.swap 0 1
        | ⟨2, _⟩ => Equiv.swap 0 2 * Equiv.swap 0 1,
        fun _ ↦ (Equiv.swap 0 2 * Equiv.swap 0 1)⁻¹⟩ := (rfl)

theorem isGeneratingVector_permThreeTwoTwoThreeCuspVector :
    permThreeTwoTwoThreeCuspVector.IsGeneratingVector := by
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · fin_cases j
    · exact @orderOf_eq_prime _ _ _ 2 ⟨by decide⟩ (by decide) (by decide)
    · exact @orderOf_eq_prime _ _ _ 2 ⟨by decide⟩ (by decide) (by decide)
    · exact @orderOf_eq_prime _ _ _ 3 ⟨by decide⟩ (by decide) (by decide)
  · rw [longProd_def, hyperbolicProd_def, branchProd_def, cuspProd_def,
      permThreeTwoTwoThreeCuspVector_def]
    simp only [List.ofFn_zero, List.prod_nil, one_mul, List.ofFn_succ, List.prod_cons,
      mul_one, Fin.isValue]
    decide
  · rw [generatesGroup_iff, eq_top_iff]; intro x _
    have hc0 : Equiv.swap (0 : Fin 3) 1 ∈
        Subgroup.closure permThreeTwoTwoThreeCuspVector.generatorSet :=
      Subgroup.subset_closure ((mem_generatorSet_iff _ _).mpr
        (Or.inr (Or.inr (Or.inl ⟨⟨0, by decide⟩, rfl⟩))))
    have hc2 : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 ∈
        Subgroup.closure permThreeTwoTwoThreeCuspVector.generatorSet :=
      Subgroup.subset_closure ((mem_generatorSet_iff _ _).mpr
        (Or.inr (Or.inr (Or.inl ⟨⟨2, by decide⟩, rfl⟩))))
    have hall : ∀ σ : Equiv.Perm (Fin 3),
        σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 * Equiv.swap 0 1 ∨
          σ = (Equiv.swap 0 2 * Equiv.swap 0 1) * (Equiv.swap 0 2 * Equiv.swap 0 1) ∨
          σ = Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 0 1) ∨
          σ = Equiv.swap 0 1 * ((Equiv.swap 0 2 * Equiv.swap 0 1) *
            (Equiv.swap 0 2 * Equiv.swap 0 1)) := by decide
    rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact hc0
    · exact hc2
    · exact Subgroup.mul_mem _ hc2 hc2
    · exact Subgroup.mul_mem _ hc0 hc2
    · exact Subgroup.mul_mem _ hc0 (Subgroup.mul_mem _ hc2 hc2)

end OrbifoldGeneratingVector

end NonVacuityWitnesses

end Orbifold
