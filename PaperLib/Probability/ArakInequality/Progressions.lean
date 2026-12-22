module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Curry
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-!
# Generalized Arithmetic Progressions, Convex GAPs, and Arak Approximation Functionals

Foundational definitions and unconditional (Lean with standard axioms) APIs for symmetric
generalized arithmetic progressions (GAPs), convex generalized arithmetic progressions (CGAPs),
closed neighborhoods, and Arak's infimal tail functionals $\beta_{r,m}$ and $\gamma_{r,s}$.

## Main declarations

* `ProbabilityTheory.SymmGAP`: symmetric generalized arithmetic progressions in an additive
  commutative group with integer box, evaluation homomorphism, image, size, properness, dilation
  (`SymmGAP.dilate`, `SymmGAP.prod_dilate_le_mul_prod`), unit-cube GAPs (`SymmGAP.unitCube`),
  and coordinate-axis direct products (`SymmGAP.pi`).
* `ProbabilityTheory.closedNhbd`, `ProbabilityTheory.closedNhbdInf`, `ProbabilityTheory.IsCGAP`,
  `ProbabilityTheory.arakBeta`, `ProbabilityTheory.IsGAPProj`, `ProbabilityTheory.arakGamma`:
  closed $\tau$-neighborhoods, CGAPs $\mathcal{K}_{r,m}$, GAP projections $\mathcal{P}_{r,s}$, and
  Arak's infimal tail functionals $\beta_{r,m}(W, \tau)$ and $\gamma_{r,s}(W, \tau)$.

## References

* Friedrich Götze, Andrei Yu. Zaitsev, *Improved applications of Arak's inequalities to the
  Littlewood--Offord problem*, arXiv:2304.02268 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Symmetric Generalized Arithmetic Progressions (GAPs) -/

section SymmGAP

/-- A symmetric generalized arithmetic progression (GAP) $P = (L, g, r)$ of rank $r$ in $E$,
with positive real dimensions $L_1, \dots, L_r > 0$ and generators $g_1, \dots, g_r \in E$. -/
@[ext]
structure SymmGAP (E : Type*) (r : ℕ) where
  /-- Positive real dimensions $L_1, \dots, L_r$ of the integer box. -/
  dims : Fin r → ℝ
  /-- Positivity of every dimension $L_j > 0$. -/
  dims_pos : ∀ j, 0 < dims j
  /-- Generators $g_1, \dots, g_r \in E$. -/
  gen : Fin r → E

namespace SymmGAP

section Box

variable {E : Type*} {r : ℕ}

/-- The symmetric integer box $\{m \in \mathbb{Z}^r : -L_j \le m_j \le L_j\}$. -/
def box (P : SymmGAP E r) : Set (Fin r → ℤ) :=
  {m | ∀ j, -(P.dims j) ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ P.dims j}

/-- Definitional unfolding of `SymmGAP.box`. -/
theorem box_def (P : SymmGAP E r) :
    P.box = {m | ∀ j, -(P.dims j) ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ P.dims j} := rfl

@[simp, grind =]
theorem mem_box_iff (P : SymmGAP E r) (m : Fin r → ℤ) :
    m ∈ P.box ↔ ∀ j, -(P.dims j) ≤ (m j : ℝ) ∧ (m j : ℝ) ≤ P.dims j := Iff.rfl

/-- Membership in `P.box` is equivalent to coordinatewise integer bounds `|m j| ≤ ⌊L_j⌋`. -/
theorem mem_box_iff_int_Icc (P : SymmGAP E r) (m : Fin r → ℤ) :
    m ∈ P.box ↔ ∀ j, m j ∈ Finset.Icc (-(⌊P.dims j⌋₊ : ℤ)) (⌊P.dims j⌋₊ : ℤ) := by
  simp only [mem_box_iff, Finset.mem_Icc]
  refine forall_congr' fun j ↦ ?_
  have hpos : 0 ≤ P.dims j := (P.dims_pos j).le
  have hfl_eq : (⌊P.dims j⌋₊ : ℤ) = ⌊P.dims j⌋ := Int.natCast_floor_eq_floor hpos
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [hfl_eq, neg_le]
      exact Int.le_floor.mpr (by exact_mod_cast (by linarith : (-(m j) : ℝ) ≤ P.dims j))
    · rw [hfl_eq]
      exact Int.le_floor.mpr h2
  · rintro ⟨h1, h2⟩
    rw [hfl_eq] at h1 h2
    have hle : (⌊P.dims j⌋ : ℝ) ≤ P.dims j := Int.floor_le (P.dims j)
    have h1' : -(⌊P.dims j⌋ : ℝ) ≤ (m j : ℝ) := by exact_mod_cast h1
    have h2' : (m j : ℝ) ≤ (⌊P.dims j⌋ : ℝ) := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩

/-- Zero belongs to `P.box`. -/
theorem zero_mem_box (P : SymmGAP E r) : (0 : Fin r → ℤ) ∈ P.box := fun j ↦ by
  have h := (P.dims_pos j).le
  exact ⟨by simpa using neg_nonpos.mpr h, by simpa using h⟩

/-- `P.box` is symmetric under negation. -/
theorem neg_mem_box {P : SymmGAP E r} {m : Fin r → ℤ} (hm : m ∈ P.box) : -m ∈ P.box := fun j ↦ by
  obtain ⟨h1, h2⟩ := hm j
  simp only [Pi.neg_apply, Int.cast_neg]
  exact ⟨by linarith, by linarith⟩

/-- `P.box` is finite. -/
theorem finite_box (P : SymmGAP E r) : P.box.Finite := by
  let S : Finset (Fin r → ℤ) :=
    Fintype.piFinset fun j : Fin r ↦ Finset.Icc (-(⌊P.dims j⌋₊ : ℤ)) (⌊P.dims j⌋₊ : ℤ)
  have hcoe : (S : Set (Fin r → ℤ)) = P.box := by
    ext m
    rw [Finset.mem_coe, Fintype.mem_piFinset, ← mem_box_iff_int_Icc]
  rw [← hcoe]
  exact S.finite_toSet

/-- The cardinality of `P.box` equals $\prod_{j=1}^r (2 \lfloor L_j \rfloor + 1)$. -/
theorem ncard_box (P : SymmGAP E r) :
    P.box.ncard = ∏ j : Fin r, (2 * ⌊P.dims j⌋₊ + 1) := by
  let S : Finset (Fin r → ℤ) :=
    Fintype.piFinset fun j : Fin r ↦ Finset.Icc (-(⌊P.dims j⌋₊ : ℤ)) (⌊P.dims j⌋₊ : ℤ)
  have hcoe : (S : Set (Fin r → ℤ)) = P.box := by
    ext m
    rw [Finset.mem_coe, Fintype.mem_piFinset, ← mem_box_iff_int_Icc]
  rw [← hcoe, Set.ncard_coe_finset, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Int.card_Icc]
  omega

/-- The $t$-dilate $P^t = (t L, g, r)$ of a symmetric GAP for $t > 0$. -/
def dilate (P : SymmGAP E r) {t : ℝ} (ht : 0 < t) : SymmGAP E r where
  dims := fun j ↦ t * P.dims j
  dims_pos := fun j ↦ mul_pos ht (P.dims_pos j)
  gen := P.gen

@[simp, grind =]
theorem dims_dilate (P : SymmGAP E r) {t : ℝ} (ht : 0 < t) (j : Fin r) :
    (P.dilate ht).dims j = t * P.dims j := rfl

@[simp, grind =]
theorem gen_dilate (P : SymmGAP E r) {t : ℝ} (ht : 0 < t) (j : Fin r) :
    (P.dilate ht).gen j = P.gen j := rfl

/-- Box-cardinality growth under dilation by any `t > 0`:
$\prod_j (2 \lfloor t L_j \rfloor + 1) \le (2 t + 1)^r \prod_j (2 \lfloor L_j \rfloor + 1)$. -/
theorem prod_dilate_le_mul_prod (P : SymmGAP E r) {t : ℝ} (ht : 0 < t) :
    ((∏ j : Fin r, (2 * ⌊t * P.dims j⌋₊ + 1) : ℕ) : ℝ) ≤
      (2 * t + 1) ^ r * ((∏ j : Fin r, (2 * ⌊P.dims j⌋₊ + 1) : ℕ) : ℝ) := by
  have hfactor : ∀ j : Fin r,
      ((2 * ⌊t * P.dims j⌋₊ + 1 : ℕ) : ℝ) ≤
        (2 * t + 1) * ((2 * ⌊P.dims j⌋₊ + 1 : ℕ) : ℝ) := fun j ↦ by
    push_cast
    have hLj := P.dims_pos j
    have hfl_t : (⌊t * P.dims j⌋₊ : ℝ) ≤ t * P.dims j := Nat.floor_le (by positivity)
    by_cases h1 : P.dims j < 1
    · have hfl0 : ⌊P.dims j⌋₊ = 0 := Nat.floor_eq_zero.mpr h1
      rw [hfl0]
      simp only [Nat.cast_zero, mul_zero, zero_add, mul_one]
      nlinarith
    · push Not at h1
      have hL_lt : P.dims j < (⌊P.dims j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (P.dims j)
      have hfl1 : (1 : ℝ) ≤ (⌊P.dims j⌋₊ : ℝ) := by
        exact_mod_cast (Nat.le_floor (by exact_mod_cast h1))
      nlinarith
  push_cast
  rw [show (2 * t + 1) ^ r = ∏ _j : Fin r, (2 * t + 1) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
  simpa using hfactor j

end Box

section AddCommGroup

variable {E : Type*} [AddCommGroup E] {r : ℕ}

/-- The linear evaluation homomorphism $\Phi_P : \mathbb{Z}^r \to E$, $m \mapsto \sum_j m_j g_j$. -/
def eval (P : SymmGAP E r) : (Fin r → ℤ) →+ E where
  toFun m := ∑ j : Fin r, m j • P.gen j
  map_zero' := by simp
  map_add' m₁ m₂ := by simp [add_zsmul, Finset.sum_add_distrib]

/-- Definitional unfolding of `SymmGAP.eval`. -/
theorem eval_def (P : SymmGAP E r) (m : Fin r → ℤ) :
    P.eval m = ∑ j : Fin r, m j • P.gen j := rfl

@[simp, grind =]
theorem eval_apply (P : SymmGAP E r) (m : Fin r → ℤ) :
    P.eval m = ∑ j : Fin r, m j • P.gen j := rfl

/-- The image $\mathrm{Image}(P) = \Phi_P(B(P)) \subseteq E$ of a symmetric GAP. -/
def image (P : SymmGAP E r) : Set E := P.eval '' P.box

/-- Definitional unfolding of `SymmGAP.image`. -/
theorem image_def (P : SymmGAP E r) : P.image = P.eval '' P.box := rfl

@[simp, grind =]
theorem mem_image_iff (P : SymmGAP E r) (x : E) :
    x ∈ P.image ↔ ∃ m ∈ P.box, ∑ j : Fin r, m j • P.gen j = x := Iff.rfl

/-- Zero always belongs to `P.image`. -/
theorem zero_mem_image (P : SymmGAP E r) : (0 : E) ∈ P.image :=
  ⟨0, P.zero_mem_box, map_zero P.eval⟩

/-- `P.image` is symmetric under negation. -/
theorem neg_mem_image {P : SymmGAP E r} {x : E} (hx : x ∈ P.image) : -x ∈ P.image := by
  obtain ⟨m, hm, rfl⟩ := hx
  exact ⟨-m, P.neg_mem_box hm, map_neg P.eval m⟩

/-- `P.image` is finite. -/
theorem finite_image (P : SymmGAP E r) : P.image.Finite :=
  P.finite_box.image P.eval

/-- The size $\mathrm{size}(P) = |\mathrm{Image}(P)|$ of a symmetric GAP. -/
def size (P : SymmGAP E r) : ℕ := P.image.ncard

/-- Definitional unfolding of `SymmGAP.size`. -/
theorem size_def (P : SymmGAP E r) : P.size = P.image.ncard := rfl

/-- Every symmetric GAP has positive size (since `0 ∈ P.image`). -/
theorem size_pos (P : SymmGAP E r) : 0 < P.size :=
  (Set.ncard_pos P.finite_image).mpr ⟨0, P.zero_mem_image⟩

/-- Universal upper bound $\mathrm{size}(P) \le \prod_{j=1}^r (2 \lfloor L_j \rfloor + 1)$. -/
theorem size_le_prod (P : SymmGAP E r) :
    P.size ≤ ∏ j : Fin r, (2 * ⌊P.dims j⌋₊ + 1) := by
  rw [size_def, image_def, ← P.ncard_box]
  exact Set.ncard_image_le P.finite_box

/-- A symmetric GAP is *proper* if its evaluation map is injective on `P.box`. -/
def IsProper (P : SymmGAP E r) : Prop := Set.InjOn P.eval P.box

/-- Definitional unfolding of `SymmGAP.IsProper`. -/
theorem isProper_def (P : SymmGAP E r) : P.IsProper ↔ Set.InjOn P.eval P.box := Iff.rfl

/-- A symmetric GAP is proper if and only if
$\mathrm{size}(P) = \prod_j (2 \lfloor L_j \rfloor + 1)$. -/
theorem isProper_iff_size_eq_prod (P : SymmGAP E r) :
    P.IsProper ↔ P.size = ∏ j : Fin r, (2 * ⌊P.dims j⌋₊ + 1) := by
  classical
  rw [isProper_def, size_def, image_def, ← P.ncard_box]
  have hcoe : (P.finite_box.toFinset : Set (Fin r → ℤ)) = P.box := P.finite_box.coe_toFinset
  have h1 : (P.finite_box.toFinset.image P.eval : Set E) = P.eval '' P.box := by
    rw [Finset.coe_image, hcoe]
  constructor
  · intro hinj
    rw [← h1, Set.ncard_coe_finset, Finset.card_image_of_injOn (hcoe.symm ▸ hinj),
      ← Set.ncard_coe_finset, hcoe]
  · intro h
    have hcard : (P.finite_box.toFinset.image P.eval).card = P.finite_box.toFinset.card := by
      rw [← Set.ncard_coe_finset, h1, h, ← Set.ncard_coe_finset, hcoe]
    simpa [hcoe] using Finset.injOn_of_card_image_eq hcard

/-- A non-proper symmetric GAP has strictly smaller size than its box cardinality. -/
theorem size_lt_prod_of_not_isProper {P : SymmGAP E r} (h : ¬ P.IsProper) :
    P.size < ∏ j : Fin r, (2 * ⌊P.dims j⌋₊ + 1) :=
  lt_of_le_of_ne P.size_le_prod (fun heq ↦ h ((P.isProper_iff_size_eq_prod).mpr heq))

/-- The canonical rank-$0$ symmetric GAP in `E`, with image `{0}`. -/
def zero (E : Type*) : SymmGAP E 0 where
  dims := Fin.elim0
  dims_pos := fun j ↦ j.elim0
  gen := Fin.elim0

@[simp, grind =]
theorem image_zero : (SymmGAP.zero E).image = {0} := by
  ext x
  simp only [mem_image_iff, Finset.univ_eq_empty, Finset.sum_empty, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, (SymmGAP.zero E).zero_mem_box, h.symm⟩⟩

@[simp, grind =]
theorem size_zero : (SymmGAP.zero E).size = 1 := by
  simp [size_def]

theorem isProper_zero : (SymmGAP.zero E).IsProper := by
  intro m₁ _ m₂ _ _
  ext j
  exact j.elim0

/-- For `1 ≤ t`, `P.image ⊆ (P.dilate ht).image`. -/
theorem image_subset_dilate (P : SymmGAP E r) {t : ℝ} (ht : 1 ≤ t) :
    P.image ⊆ (P.dilate (zero_lt_one.trans_le ht)).image := by
  rintro x ⟨m, hm, rfl⟩
  refine ⟨m, fun j ↦ ?_, rfl⟩
  obtain ⟨h1, h2⟩ := hm j
  have hL : P.dims j ≤ t * P.dims j := le_mul_of_one_le_left (P.dims_pos j).le ht
  exact ⟨by dsimp [dilate]; linarith, by dsimp [dilate]; linarith⟩

/-- Size upper bound for a dilated GAP. -/
theorem size_dilate_le (P : SymmGAP E r) {t : ℝ} (ht : 0 < t) :
    (P.dilate ht).size ≤ ∏ j : Fin r, (2 * ⌊t * P.dims j⌋₊ + 1) :=
  (P.dilate ht).size_le_prod

/-- Image of a symmetric GAP under an additive group homomorphism `f : E →+ F`. -/
def map {F : Type*} [AddCommGroup F] (P : SymmGAP E r) (f : E →+ F) : SymmGAP F r where
  dims := P.dims
  dims_pos := P.dims_pos
  gen := fun j ↦ f (P.gen j)

/-- `image` commutes with `SymmGAP.map`. -/
theorem image_map {F : Type*} [AddCommGroup F] (P : SymmGAP E r) (f : E →+ F) :
    (P.map f).image = f '' P.image := by
  ext y
  simp only [mem_image_iff, Set.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨∑ j : Fin r, m j • P.gen j, ⟨m, hm, rfl⟩, ?_⟩
    simp [SymmGAP.map, map_sum, map_zsmul]
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨m, hm, by simp [SymmGAP.map, map_sum, map_zsmul]⟩

/-- Mapping by an additive homomorphism cannot increase GAP size. -/
theorem size_map_le {F : Type*} [AddCommGroup F] (P : SymmGAP E r) (f : E →+ F) :
    (P.map f).size ≤ P.size := by
  rw [size_def, size_def, image_map]
  exact Set.ncard_image_le P.finite_image

/-- The unit-cube symmetric GAP with dimensions all equal to `1` and generators `g`. -/
def unitCube (g : Fin r → E) : SymmGAP E r where
  dims := fun _ ↦ 1
  dims_pos := fun _ ↦ zero_lt_one
  gen := g

/-- Elements of `(SymmGAP.unitCube g).image` are precisely `{-1, 0, 1}`-linear combinations
of `g`. -/
theorem mem_image_unitCube_iff (g : Fin r → E) (x : E) :
    x ∈ (SymmGAP.unitCube g).image ↔
      ∃ m : Fin r → ℤ, (∀ j, m j ∈ ({-1, 0, 1} : Set ℤ)) ∧ ∑ j : Fin r, m j • g j = x := by
  simp only [mem_image_iff, mem_box_iff_int_Icc, unitCube, Nat.floor_one, Nat.cast_one,
    Finset.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine exists_congr fun m ↦ and_congr_left fun _ ↦ forall_congr' fun j ↦ ?_
  omega

/-- The unit-cube GAP of rank `r` has size at most `3 ^ r`. -/
theorem size_unitCube_le (g : Fin r → E) : (SymmGAP.unitCube g).size ≤ 3 ^ r := by
  have h := (SymmGAP.unitCube g).size_le_prod
  simpa [unitCube] using h

end AddCommGroup

section DirectProduct

/-- Direct product of 1D symmetric GAPs $P_j$ ($j \in \mathrm{Fin}\,d$) as a symmetric GAP in
$\mathbb{R}^d$ of rank $R = \sum_j l_j$ whose generators are supported on single coordinates. -/
def pi {d : ℕ} {l : Fin d → ℕ} (P : ∀ j : Fin d, SymmGAP ℝ (l j)) :
    SymmGAP (EuclideanSpace ℝ (Fin d)) (∑ j : Fin d, l j) where
  dims := fun s ↦ (P (finSigmaFinEquiv.symm s).1).dims (finSigmaFinEquiv.symm s).2
  dims_pos := fun s ↦ (P (finSigmaFinEquiv.symm s).1).dims_pos (finSigmaFinEquiv.symm s).2
  gen := fun s ↦
    WithLp.toLp 2 (Pi.single (finSigmaFinEquiv.symm s).1
      ((P (finSigmaFinEquiv.symm s).1).gen (finSigmaFinEquiv.symm s).2))

/-- Coordinate description of the generators of `SymmGAP.pi P`: each generator has at most one
nonzero coordinate, equal to the corresponding 1D generator. -/
theorem gen_pi_apply {d : ℕ} {l : Fin d → ℕ} (P : ∀ j : Fin d, SymmGAP ℝ (l j))
    (s : Fin (∑ j : Fin d, l j)) (j : Fin d) :
    (SymmGAP.pi P).gen s j =
      if h : (finSigmaFinEquiv.symm s).1 = j then
        (P j).gen (h ▸ (finSigmaFinEquiv.symm s).2)
      else 0 := by
  dsimp only [SymmGAP.pi, WithLp.ofLp_toLp]
  by_cases h : (finSigmaFinEquiv.symm s).1 = j
  · subst h
    simp [Pi.single_eq_same]
  · simp [h]

private lemma dims_pi_finSigmaFinEquiv {d : ℕ} {l : Fin d → ℕ} (P : ∀ j : Fin d, SymmGAP ℝ (l j))
    (j : Fin d) (k : Fin (l j)) :
    (SymmGAP.pi P).dims (finSigmaFinEquiv ⟨j, k⟩) = (P j).dims k := by
  dsimp only [SymmGAP.pi]
  rw [Equiv.symm_apply_apply]

private lemma gen_pi_finSigmaFinEquiv_same {d : ℕ} {l : Fin d → ℕ}
    (P : ∀ j : Fin d, SymmGAP ℝ (l j)) (j : Fin d) (k : Fin (l j)) :
    (SymmGAP.pi P).gen (finSigmaFinEquiv ⟨j, k⟩) j = (P j).gen k := by
  dsimp only [SymmGAP.pi, WithLp.ofLp_toLp]
  rw [Equiv.symm_apply_apply]
  simp [Pi.single_eq_same]

/-- Coordinatewise evaluation of `(SymmGAP.pi P).eval`. -/
theorem eval_pi_apply {d : ℕ} {l : Fin d → ℕ} (P : ∀ j : Fin d, SymmGAP ℝ (l j))
    (m : Fin (∑ j : Fin d, l j) → ℤ) (j : Fin d) :
    (SymmGAP.pi P).eval m j =
      (P j).eval (fun k : Fin (l j) ↦ m (finSigmaFinEquiv ⟨j, k⟩)) := by
  classical
  rw [eval_apply, eval_apply]
  have hsum_coord : (∑ s : Fin (∑ i : Fin d, l i), m s • (SymmGAP.pi P).gen s) j =
      ∑ s : Fin (∑ i : Fin d, l i), (m s : ℝ) * (SymmGAP.pi P).gen s j := by
    change EuclideanSpace.proj j (∑ s : Fin (∑ i : Fin d, l i), m s • (SymmGAP.pi P).gen s) = _
    simp [map_sum, map_zsmul, zsmul_eq_mul]
  rw [hsum_coord, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  have hinner : ∀ i : Fin d,
      ∑ k : Fin (l i), (m (finSigmaFinEquiv ⟨i, k⟩) : ℝ) *
          (SymmGAP.pi P).gen (finSigmaFinEquiv ⟨i, k⟩) j =
        if i = j then ∑ k : Fin (l j), m (finSigmaFinEquiv ⟨j, k⟩) • (P j).gen k else 0 := by
    intro i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, zsmul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gen_pi_finSigmaFinEquiv_same]
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [gen_pi_apply]
      simp [hij]
  simp_rw [hinner]
  simp

/-- The image of `SymmGAP.pi P` is the Cartesian product of the images `(P j).image`. -/
theorem image_pi {d : ℕ} {l : Fin d → ℕ} (P : ∀ j : Fin d, SymmGAP ℝ (l j))
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ (SymmGAP.pi P).image ↔ ∀ j : Fin d, x j ∈ (P j).image := by
  constructor
  · rintro ⟨m, hm, rfl⟩ j
    refine ⟨fun k ↦ m (finSigmaFinEquiv ⟨j, k⟩), fun k ↦ ?_, (eval_pi_apply P m j).symm⟩
    have hmk := hm (finSigmaFinEquiv ⟨j, k⟩)
    rwa [dims_pi_finSigmaFinEquiv] at hmk
  · intro hx
    choose m hm_box hm_eq using hx
    let M : Fin (∑ j : Fin d, l j) → ℤ := fun s ↦
      m (finSigmaFinEquiv.symm s).1 (finSigmaFinEquiv.symm s).2
    refine ⟨M, fun s ↦ ?_, ?_⟩
    · simpa [SymmGAP.pi, M] using hm_box (finSigmaFinEquiv.symm s).1 (finSigmaFinEquiv.symm s).2
    · ext j
      rw [eval_pi_apply]
      have hM : (fun k : Fin (l j) ↦ M (finSigmaFinEquiv ⟨j, k⟩)) = m j := by
        ext k
        dsimp only [M]
        rw [Equiv.symm_apply_apply]
      rw [hM]
      exact hm_eq j

/-- The size of `SymmGAP.pi P` equals the product $\prod_j \mathrm{size}(P_j)$. -/
theorem size_pi {d : ℕ} {l : Fin d → ℕ} (P : ∀ j : Fin d, SymmGAP ℝ (l j)) :
    (SymmGAP.pi P).size = ∏ j : Fin d, (P j).size := by
  classical
  let S : Finset (EuclideanSpace ℝ (Fin d)) :=
    (Fintype.piFinset fun j : Fin d ↦ (P j).finite_image.toFinset).map
      ⟨WithLp.toLp 2, WithLp.toLp_injective 2⟩
  have hS_coe : (S : Set (EuclideanSpace ℝ (Fin d))) = (SymmGAP.pi P).image := by
    ext x
    simp only [S, Finset.coe_map, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset,
      Set.Finite.mem_toFinset, image_pi]
    constructor
    · rintro ⟨y, hy, rfl⟩ j; exact hy j
    · intro hx; exact ⟨WithLp.ofLp x, hx, rfl⟩
  rw [size_def, ← hS_coe, Set.ncard_coe_finset, Finset.card_map, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [size_def, Set.ncard_eq_toFinset_card _ (P j).finite_image]

/-- The direct product `SymmGAP.pi P` is proper whenever every factor `P j` is proper. -/
theorem isProper_pi {d : ℕ} {l : Fin d → ℕ} {P : ∀ j : Fin d, SymmGAP ℝ (l j)}
    (hP : ∀ j : Fin d, (P j).IsProper) : (SymmGAP.pi P).IsProper := by
  rw [isProper_iff_size_eq_prod, size_pi]
  have hprod : ∏ j : Fin d, (P j).size =
      ∏ j : Fin d, ∏ k : Fin (l j), (2 * ⌊(P j).dims k⌋₊ + 1) :=
    Finset.prod_congr rfl fun j _ ↦ (P j).isProper_iff_size_eq_prod.mp (hP j)
  rw [hprod]
  symm
  rw [← Equiv.prod_comp finSigmaFinEquiv, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
  rw [dims_pi_finSigmaFinEquiv]

end DirectProduct

end SymmGAP

end SymmGAP

/-! ### 2. Closed Neighborhoods, CGAPs ($\mathcal{K}_{r,m}$), $\beta_{r,m}$, and $\gamma_{r,s}$ -/

section ArakSets

/-- The closed $\tau$-neighborhood
$[K]_\tau = \{x \in \mathbb{R} : \exists y \in K, |x - y| \le \tau\}$. -/
def closedNhbd (K : Set ℝ) (τ : ℝ) : Set ℝ :=
  {x | ∃ y ∈ K, |x - y| ≤ τ}

/-- Definitional unfolding of `ProbabilityTheory.closedNhbd`. -/
theorem closedNhbd_def (K : Set ℝ) (τ : ℝ) :
    closedNhbd K τ = {x | ∃ y ∈ K, |x - y| ≤ τ} := rfl

@[simp, grind =]
theorem mem_closedNhbd_iff {K : Set ℝ} {τ x : ℝ} :
    x ∈ closedNhbd K τ ↔ ∃ y ∈ K, |x - y| ≤ τ := Iff.rfl

/-- Every set is contained in its closed $\tau$-neighborhood for `0 ≤ τ`. -/
theorem subset_closedNhbd {K : Set ℝ} {τ : ℝ} (hτ : 0 ≤ τ) : K ⊆ closedNhbd K τ :=
  fun x hx ↦ ⟨x, hx, by simpa using hτ⟩

/-- `closedNhbd` is monotone in the set argument. -/
theorem closedNhbd_mono_set {K₁ K₂ : Set ℝ} (hK : K₁ ⊆ K₂) (τ : ℝ) :
    closedNhbd K₁ τ ⊆ closedNhbd K₂ τ :=
  fun _ ⟨y, hy, h⟩ ↦ ⟨y, hK hy, h⟩

/-- `closedNhbd` is monotone in the radius argument. -/
theorem closedNhbd_mono_radius (K : Set ℝ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    closedNhbd K τ₁ ⊆ closedNhbd K τ₂ :=
  fun _ ⟨y, hy, h⟩ ↦ ⟨y, hy, h.trans hτ⟩

/-- The closed $\tau$-neighborhood of a finite set `K ⊆ ℝ` is closed. -/
theorem isClosed_closedNhbd_of_finite {K : Set ℝ} (hK : K.Finite) (τ : ℝ) :
    IsClosed (closedNhbd K τ) := by
  have heq : closedNhbd K τ = ⋃ y ∈ K, Metric.closedBall y τ := by
    ext x; simp [closedNhbd, Metric.mem_closedBall, Real.dist_eq]
  rw [heq]
  exact hK.isClosed_biUnion fun y _ ↦ Metric.isClosed_closedBall

/-- The closed $\tau$-neighborhood of a finite set `K ⊆ ℝ` is measurable. -/
theorem measurableSet_closedNhbd_of_finite {K : Set ℝ} (hK : K.Finite) (τ : ℝ) :
    MeasurableSet (closedNhbd K τ) :=
  (isClosed_closedNhbd_of_finite hK τ).measurableSet

/-- The closed $\tau$-neighborhood of `{0}` is `[-τ, τ]`. -/
@[simp, grind =]
theorem closedNhbd_zero_singleton (τ : ℝ) : closedNhbd ({0} : Set ℝ) τ = Set.Icc (-τ) τ := by
  ext x
  simp only [closedNhbd, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left, sub_zero,
    abs_le, Set.mem_Icc]

/-- Symmetry of `closedNhbd K τ` when `K` is symmetric. -/
theorem neg_mem_closedNhbd_iff {K : Set ℝ} (hK : ∀ y ∈ K, -y ∈ K) (τ x : ℝ) :
    -x ∈ closedNhbd K τ ↔ x ∈ closedNhbd K τ := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨-y, hK y hy, ?_⟩
    rwa [show x - -y = -(-x - y) by ring, abs_neg]
  · rintro ⟨y, hy, hxy⟩
    refine ⟨-y, hK y hy, ?_⟩
    rwa [show -x - -y = -(x - y) by ring, abs_neg]

/-- The closed $\tau$-neighborhood in the $\ell^\infty$ norm on $\mathbb{R}^d$. -/
def closedNhbdInf {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ y ∈ K, ∀ j : Fin d, |x j - y j| ≤ τ}

/-- Definitional unfolding of `ProbabilityTheory.closedNhbdInf`. -/
theorem closedNhbdInf_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) (τ : ℝ) :
    closedNhbdInf K τ = {x | ∃ y ∈ K, ∀ j : Fin d, |x j - y j| ≤ τ} := rfl

@[simp, grind =]
theorem mem_closedNhbdInf_iff {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} {τ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedNhbdInf K τ ↔ ∃ y ∈ K, ∀ j : Fin d, |x j - y j| ≤ τ := Iff.rfl

/-- For a product set $K = \prod_j K_j$, `[K]_τ` in the $\ell^\infty$ norm is $\prod_j [K_j]_τ$. -/
theorem closedNhbdInf_pi {d : ℕ} (K : Fin d → Set ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ closedNhbdInf {y : EuclideanSpace ℝ (Fin d) | ∀ j, y j ∈ K j} τ ↔
      ∀ j : Fin d, x j ∈ closedNhbd (K j) τ := by
  constructor
  · rintro ⟨y, hy, hxy⟩ j; exact ⟨y j, hy j, hxy j⟩
  · intro hx
    choose y hy hxy using hx
    exact ⟨WithLp.toLp 2 y, hy, hxy⟩

/-- A set $K \subset \mathbb{R}$ belongs to the CGAP class $\mathcal{K}_{r,m}$ if
$K = \{\langle \nu, h \rangle : \nu \in \mathbb{Z}^r \cap V\}$ for some $h \in \mathbb{R}^r$ and
some closed symmetric convex set $V \subset \mathbb{R}^r$ containing $0$ with
$|V \cap \mathbb{Z}^r| \le m$. -/
def IsCGAP (r m : ℕ) (K : Set ℝ) : Prop :=
  ∃ (h : EuclideanSpace ℝ (Fin r)) (V : Set (EuclideanSpace ℝ (Fin r))),
    IsClosed V ∧ Convex ℝ V ∧ (∀ x ∈ V, -x ∈ V) ∧ (0 : EuclideanSpace ℝ (Fin r)) ∈ V ∧
      ({ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V}).Finite ∧
      ({ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V}).ncard ≤ m ∧
      K = {x : ℝ | ∃ ν : Fin r → ℤ,
        WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V ∧ x = ∑ j : Fin r, (ν j : ℝ) * h j}

/-- Definitional unfolding of `ProbabilityTheory.IsCGAP`. -/
theorem isCGAP_def (r m : ℕ) (K : Set ℝ) :
    IsCGAP r m K ↔
      ∃ (h : EuclideanSpace ℝ (Fin r)) (V : Set (EuclideanSpace ℝ (Fin r))),
        IsClosed V ∧ Convex ℝ V ∧ (∀ x ∈ V, -x ∈ V) ∧ (0 : EuclideanSpace ℝ (Fin r)) ∈ V ∧
          ({ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V}).Finite ∧
          ({ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V}).ncard ≤ m ∧
          K = {x : ℝ | ∃ ν : Fin r → ℤ,
            WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V ∧ x = ∑ j : Fin r, (ν j : ℝ) * h j} :=
  Iff.rfl

/-- `{0}` belongs to $\mathcal{K}_{r,m}$ whenever $m \ge 1$. -/
theorem isCGAP_singleton_zero (r : ℕ) {m : ℕ} (hm : 0 < m) : IsCGAP r m {0} := by
  have heq : {ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ ({0} : Set _)} = {0} := by
    ext ν
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h; ext j
      have hj : (ν j : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v j) h
      exact Int.cast_eq_zero.mp hj
    · rintro rfl; ext j; simp
  refine ⟨0, {0}, isClosed_singleton, convex_singleton 0, by simp, rfl, ?_, ?_, ?_⟩
  · rw [heq]; exact Set.finite_singleton 0
  · rw [heq, Set.ncard_singleton]; omega
  · ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, PiLp.zero_apply, mul_zero,
      Finset.sum_const_zero]
    exact ⟨fun h ↦ ⟨0, by ext j; simp, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- For `r = 0` and `m ≥ 1`, $\mathcal{K}_{0,m}$ consists solely of `{0}`. -/
theorem isCGAP_zero_rank_iff {m : ℕ} (hm : 0 < m) (K : Set ℝ) :
    IsCGAP 0 m K ↔ K = {0} := by
  constructor
  · rintro ⟨_, V, _, _, _, h0V, _, _, rfl⟩
    ext x
    simp only [Set.mem_ofPred_eq, Finset.univ_eq_empty, Finset.sum_empty, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨0, ?_, h⟩⟩
    have h0 : WithLp.toLp 2 (fun j : Fin 0 ↦ ((0 : Fin 0 → ℤ) j : ℝ)) = 0 := by
      ext j; exact j.elim0
    rwa [h0]
  · rintro rfl; exact isCGAP_singleton_zero 0 hm

/-- Every CGAP in $\mathcal{K}_{r,m}$ is finite. -/
theorem IsCGAP.finite {r m : ℕ} {K : Set ℝ} (hK : IsCGAP r m K) : K.Finite := by
  obtain ⟨h, V, _, _, _, _, hfin, _, rfl⟩ := hK
  have heq : {x : ℝ | ∃ ν : Fin r → ℤ, WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V ∧
      x = ∑ j : Fin r, (ν j : ℝ) * h j} =
      (fun ν : Fin r → ℤ ↦ ∑ j : Fin r, (ν j : ℝ) * h j) ''
        {ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V} := by
    ext x; simp [eq_comm]
  rw [heq]
  exact hfin.image _

/-- Every CGAP in $\mathcal{K}_{r,m}$ has cardinality at most `m`. -/
theorem IsCGAP.ncard_le {r m : ℕ} {K : Set ℝ} (hK : IsCGAP r m K) : K.ncard ≤ m := by
  obtain ⟨h, V, _, _, _, _, hfin, hcard, rfl⟩ := hK
  have heq : {x : ℝ | ∃ ν : Fin r → ℤ, WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V ∧
      x = ∑ j : Fin r, (ν j : ℝ) * h j} =
      (fun ν : Fin r → ℤ ↦ ∑ j : Fin r, (ν j : ℝ) * h j) ''
        {ν : Fin r → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V} := by
    ext x; simp [eq_comm]
  rw [heq]
  exact (Set.ncard_image_le hfin).trans hcard

/-- Zero belongs to every CGAP in $\mathcal{K}_{r,m}$. -/
theorem IsCGAP.zero_mem {r m : ℕ} {K : Set ℝ} (hK : IsCGAP r m K) : (0 : ℝ) ∈ K := by
  obtain ⟨h, V, _, _, _, h0V, _, _, rfl⟩ := hK
  have h0 : WithLp.toLp 2 (fun j : Fin r ↦ ((0 : Fin r → ℤ) j : ℝ)) = 0 := by ext j; simp
  exact ⟨0, h0 ▸ h0V, by simp⟩

/-- Every CGAP in $\mathcal{K}_{r,m}$ is symmetric under negation. -/
theorem IsCGAP.neg_mem {r m : ℕ} {K : Set ℝ} (hK : IsCGAP r m K) {x : ℝ} (hx : x ∈ K) :
    -x ∈ K := by
  obtain ⟨h, V, _, _, hsymm, _, _, _, rfl⟩ := hK
  obtain ⟨ν, hνV, rfl⟩ := hx
  have hneg : WithLp.toLp 2 (fun j : Fin r ↦ ((-ν) j : ℝ)) =
      -WithLp.toLp 2 (fun j : Fin r ↦ (ν j : ℝ)) := by ext j; simp
  exact ⟨-ν, hneg ▸ hsymm _ hνV, by simp [Finset.sum_neg_distrib]⟩

/-- Monotonicity of `IsCGAP` in the size bound `m`. -/
theorem IsCGAP.mono_m {r m₁ m₂ : ℕ} {K : Set ℝ} (hm : m₁ ≤ m₂) (hK : IsCGAP r m₁ K) :
    IsCGAP r m₂ K := by
  obtain ⟨h, V, h1, h2, h3, h4, h5, h6, h7⟩ := hK
  exact ⟨h, V, h1, h2, h3, h4, h5, h6.trans hm, h7⟩

private lemma fin_sum_restrict {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {M : Type*} [AddCommMonoid M]
    (f : Fin r₁ → M) :
    ∑ j : Fin r₂, (if hj : (j : ℕ) < r₁ then f ⟨j, hj⟩ else 0) = ∑ j : Fin r₁, f j := by
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ if hn : n < r₁ then f ⟨n, hn⟩ else 0) r₂,
    ← Finset.sum_subset (Finset.range_mono hr) (fun n _ hn ↦ by
      have : ¬ n < r₁ := by simpa using hn
      simp [this]),
    ← Fin.sum_univ_eq_sum_range (fun n ↦ if hn : n < r₁ then f ⟨n, hn⟩ else 0) r₁]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.isLt]

/-- Monotonicity of `IsCGAP` in the rank `r`. -/
theorem IsCGAP.mono_r {r₁ r₂ m : ℕ} {K : Set ℝ} (hr : r₁ ≤ r₂) (hK : IsCGAP r₁ m K) :
    IsCGAP r₂ m K := by
  obtain ⟨h, V, hVcl, hVconv, hVsymm, hV0, hfin, hcard, rfl⟩ := hK
  let emb : EuclideanSpace ℝ (Fin r₁) →ₗ[ℝ] EuclideanSpace ℝ (Fin r₂) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun j ↦ if hj : (j : ℕ) < r₁ then v ⟨j, hj⟩ else 0
      map_add' := fun u v ↦ by ext j; dsimp; split_ifs <;> simp
      map_smul' := fun c v ↦ by ext j; dsimp; split_ifs <;> simp }
  let proj : EuclideanSpace ℝ (Fin r₂) →L[ℝ] EuclideanSpace ℝ (Fin r₁) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w ↦ WithLp.toLp 2 fun j ↦ w (Fin.castLE hr j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  have hproj_emb : ∀ v : EuclideanSpace ℝ (Fin r₁), proj (emb v) = v := fun v ↦ by
    ext j
    change (if hj : (j : ℕ) < r₁ then v ⟨j, hj⟩ else 0) = v j
    simp [j.isLt]
  let V' : Set (EuclideanSpace ℝ (Fin r₂)) :=
    {w | proj w ∈ V ∧ ∀ j : Fin r₂, ¬ (j : ℕ) < r₁ → w j = 0}
  let h' : EuclideanSpace ℝ (Fin r₂) := emb h
  have hV'_eq : V' = emb '' V := by
    ext w
    constructor
    · rintro ⟨hwV, hw0⟩
      refine ⟨proj w, hwV, ?_⟩
      ext j
      dsimp only [emb, proj, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.coe_toContinuousLinearMap', WithLp.ofLp_toLp]
      split_ifs with hj
      · rfl
      · exact (hw0 j hj).symm
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(hproj_emb v).symm ▸ hv, fun j hj ↦ by simp [emb, hj]⟩
  have hV'_cl : IsClosed V' := by
    have h1 : IsClosed {w : EuclideanSpace ℝ (Fin r₂) | proj w ∈ V} :=
      hVcl.preimage proj.continuous
    have h2 : IsClosed {w : EuclideanSpace ℝ (Fin r₂) |
        ∀ j : Fin r₂, ¬ (j : ℕ) < r₁ → w j = 0} := by
      have : {w : EuclideanSpace ℝ (Fin r₂) | ∀ j : Fin r₂, ¬ (j : ℕ) < r₁ → w j = 0} =
          ⋂ j : Fin r₂, ⋂ (_ : ¬ (j : ℕ) < r₁), {w | w j = 0} := by ext w; simp
      rw [this]
      exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_eq (EuclideanSpace.proj j).continuous continuous_const
    exact h1.inter h2
  have hV'_conv : Convex ℝ V' := hV'_eq ▸ hVconv.linear_image emb
  have hV'_symm : ∀ w ∈ V', -w ∈ V' := fun w ⟨h1, h2⟩ ↦
    ⟨by rw [map_neg]; exact hVsymm _ h1, fun j hj ↦ by simp [h2 j hj]⟩
  have hV'_0 : (0 : EuclideanSpace ℝ (Fin r₂)) ∈ V' := ⟨by simpa using hV0, fun _ _ ↦ rfl⟩
  let embZ : (Fin r₁ → ℤ) → (Fin r₂ → ℤ) := fun ν j ↦ if hj : (j : ℕ) < r₁ then ν ⟨j, hj⟩ else 0
  have hembZ_inj : Function.Injective embZ := fun ν₁ ν₂ heq ↦ by
    ext j
    have := congrFun heq (Fin.castLE hr j)
    simpa [embZ, j.isLt] using this
  have hlat_eq : {ν : Fin r₂ → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V'} =
      embZ '' {ν : Fin r₁ → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V} := by
    ext ν
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j ↦ ν (Fin.castLE hr j), h1, ?_⟩
      ext j
      dsimp only [embZ]
      split_ifs with hj
      · rfl
      · have h0 : (ν j : ℝ) = 0 := h2 j hj
        exact (Int.cast_eq_zero.mp h0).symm
    · rintro ⟨ν₀, hν₀, rfl⟩
      have hemb_vec : WithLp.toLp 2 (fun j : Fin r₂ ↦ (embZ ν₀ j : ℝ)) =
          emb (WithLp.toLp 2 fun j : Fin r₁ ↦ (ν₀ j : ℝ)) := by
        ext j; dsimp only [embZ, emb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
        split_ifs <;> simp
      change WithLp.toLp 2 (fun j : Fin r₂ ↦ (embZ ν₀ j : ℝ)) ∈ V'
      rw [hemb_vec, hV'_eq]
      exact ⟨_, hν₀, rfl⟩
  have hsum_emb : ∀ ν₀ : Fin r₁ → ℤ,
      ∑ j : Fin r₂, ((embZ ν₀ j : ℤ) : ℝ) * h' j = ∑ j : Fin r₁, (ν₀ j : ℝ) * h j := fun ν₀ ↦ by
    have hstep : ∀ j : Fin r₂, ((embZ ν₀ j : ℤ) : ℝ) * h' j =
        if hj : (j : ℕ) < r₁ then (ν₀ ⟨j, hj⟩ : ℝ) * h ⟨j, hj⟩ else 0 := fun j ↦ by
      dsimp only [embZ, h', emb, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
      split_ifs <;> simp
    simp_rw [hstep]
    exact fin_sum_restrict hr (fun j : Fin r₁ ↦ (ν₀ j : ℝ) * h j)
  refine ⟨h', V', hV'_cl, hV'_conv, hV'_symm, hV'_0, hlat_eq ▸ hfin.image embZ, ?_, ?_⟩
  · rw [hlat_eq, Set.ncard_image_of_injective _ hembZ_inj]; exact hcard
  · ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ν₀, hν₀, rfl⟩
      have hmem : embZ ν₀ ∈ {ν : Fin r₂ → ℤ | WithLp.toLp 2 (fun j ↦ (ν j : ℝ)) ∈ V'} :=
        hlat_eq ▸ ⟨ν₀, hν₀, rfl⟩
      exact ⟨embZ ν₀, hmem, (hsum_emb ν₀).symm⟩
    · rintro ⟨ν, hνV', rfl⟩
      have hν_mem : ν ∈ embZ '' {ν₀ : Fin r₁ → ℤ | WithLp.toLp 2 (fun j ↦ (ν₀ j : ℝ)) ∈ V} :=
        hlat_eq ▸ hνV'
      obtain ⟨ν₀, hν₀, rfl⟩ := hν_mem
      exact ⟨ν₀, hν₀, hsum_emb ν₀⟩

/-- Arak's CGAP tail functional $\beta_{r,m}(W, \tau) = \inf_{K \in \mathcal{K}_{r,m}}
W(\mathbb{R} \setminus [K]_\tau)$. -/
def arakBeta (r m : ℕ) (W : Measure ℝ) (τ : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ K : Set ℝ, IsCGAP r m K ∧ x = W.real (closedNhbd K τ)ᶜ}

/-- Definitional unfolding of `ProbabilityTheory.arakBeta`. -/
theorem arakBeta_def (r m : ℕ) (W : Measure ℝ) (τ : ℝ) :
    arakBeta r m W τ =
      sInf {x : ℝ | ∃ K : Set ℝ, IsCGAP r m K ∧ x = W.real (closedNhbd K τ)ᶜ} := rfl

/-- `arakBeta r m W τ` is always nonnegative. -/
theorem arakBeta_nonneg (r m : ℕ) (W : Measure ℝ) (τ : ℝ) : 0 ≤ arakBeta r m W τ :=
  Real.sInf_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ measureReal_nonneg

/-- Any CGAP `K ∈ K_{r,m}` upper-bounds `arakBeta r m W τ`. -/
theorem arakBeta_le_of_isCGAP {r m : ℕ} {K : Set ℝ} (hK : IsCGAP r m K)
    (W : Measure ℝ) (τ : ℝ) :
    arakBeta r m W τ ≤ W.real (closedNhbd K τ)ᶜ :=
  csInf_le ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ measureReal_nonneg⟩ ⟨K, hK, rfl⟩

/-- At rank `r = 0` and `m ≥ 1`, `arakBeta 0 m W τ = W.real {x | τ < |x|}`. -/
theorem arakBeta_zero_rank {m : ℕ} (hm : 0 < m) (W : Measure ℝ) (τ : ℝ) :
    arakBeta 0 m W τ = W.real {x : ℝ | τ < |x|} := by
  have hcompl : (closedNhbd ({0} : Set ℝ) τ)ᶜ = {x : ℝ | τ < |x|} := by
    ext x; simp [closedNhbd, not_le]
  have hset : {x : ℝ | ∃ K : Set ℝ, IsCGAP 0 m K ∧ x = W.real (closedNhbd K τ)ᶜ} =
      {W.real {x : ℝ | τ < |x|}} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isCGAP_zero_rank_iff hm]
    exact ⟨fun ⟨_, hK, hx⟩ ↦ hx.trans (by rw [hK, hcompl]),
      fun hx ↦ ⟨{0}, rfl, hx.trans (by rw [hcompl])⟩⟩
  rw [arakBeta_def, hset, csInf_singleton]

/-- Monotonicity of `arakBeta` in the measure `W`. -/
theorem arakBeta_mono_measure (r : ℕ) {m : ℕ} (hm : 0 < m) {W₁ W₂ : Measure ℝ}
    [IsFiniteMeasure W₂] (hW : W₁ ≤ W₂) (τ : ℝ) :
    arakBeta r m W₁ τ ≤ arakBeta r m W₂ τ := by
  have hne : {x : ℝ | ∃ K : Set ℝ, IsCGAP r m K ∧ x = W₂.real (closedNhbd K τ)ᶜ}.Nonempty :=
    ⟨_, {0}, isCGAP_singleton_zero r hm, rfl⟩
  refine le_csInf hne ?_
  rintro x ⟨K, hK, rfl⟩
  refine (arakBeta_le_of_isCGAP hK W₁ τ).trans ?_
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top W₂ _) (hW _)

/-- Antitonicity of `arakBeta` in the radius `τ`. -/
theorem arakBeta_anti_tau (r : ℕ) {m : ℕ} (hm : 0 < m) (W : Measure ℝ) [IsFiniteMeasure W]
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    arakBeta r m W τ₂ ≤ arakBeta r m W τ₁ := by
  have hne : {x : ℝ | ∃ K : Set ℝ, IsCGAP r m K ∧ x = W.real (closedNhbd K τ₁)ᶜ}.Nonempty :=
    ⟨_, {0}, isCGAP_singleton_zero r hm, rfl⟩
  refine le_csInf hne ?_
  rintro x ⟨K, hK, rfl⟩
  exact (arakBeta_le_of_isCGAP hK W τ₂).trans
    (measureReal_mono (Set.compl_subset_compl.mpr (closedNhbd_mono_radius K hτ))
      (measure_ne_top W _))

/-- Antitonicity of `arakBeta` in the cardinality parameter `m`. -/
theorem arakBeta_anti_m (r : ℕ) {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm : m₁ ≤ m₂)
    (W : Measure ℝ) (τ : ℝ) :
    arakBeta r m₂ W τ ≤ arakBeta r m₁ W τ := by
  refine csInf_le_csInf ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ measureReal_nonneg⟩
    ⟨_, {0}, isCGAP_singleton_zero r hm₁, rfl⟩ ?_
  rintro x ⟨K, hK, rfl⟩
  exact ⟨K, hK.mono_m hm, rfl⟩

/-- If `arakBeta r m W τ < ε` and `0 < m`, there exists `K ∈ K_{r,m}` with
`W.real (closedNhbd K τ)ᶜ < ε`. -/
theorem exists_isCGAP_measureReal_compl_lt {r m : ℕ} (hm : 0 < m) {W : Measure ℝ} {τ ε : ℝ}
    (h : arakBeta r m W τ < ε) :
    ∃ K : Set ℝ, IsCGAP r m K ∧ W.real (closedNhbd K τ)ᶜ < ε := by
  have hne : {x : ℝ | ∃ K : Set ℝ, IsCGAP r m K ∧ x = W.real (closedNhbd K τ)ᶜ}.Nonempty :=
    ⟨_, {0}, isCGAP_singleton_zero r hm, rfl⟩
  obtain ⟨x, ⟨K, hK, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hne h
  exact ⟨K, hK, hx⟩

/-- A set $K \subset \mathbb{R}$ belongs to $\mathcal{P}_{r,s}$ if
$K = \{\langle \nu, h \rangle : \nu \in \mathrm{Image}(P)\}$ for some $h \in \mathbb{R}^r$ and
some symmetric GAP $P$ in $\mathbb{Z}^r$ of rank $r$ and size $\le s$. -/
def IsGAPProj (r s : ℕ) (K : Set ℝ) : Prop :=
  ∃ (h : EuclideanSpace ℝ (Fin r)) (P : SymmGAP (Fin r → ℤ) r),
    P.size ≤ s ∧
      K = {x : ℝ | ∃ ν ∈ P.image, x = ∑ j : Fin r, (ν j : ℝ) * h j}

/-- Definitional unfolding of `ProbabilityTheory.IsGAPProj`. -/
theorem isGAPProj_def (r s : ℕ) (K : Set ℝ) :
    IsGAPProj r s K ↔
      ∃ (h : EuclideanSpace ℝ (Fin r)) (P : SymmGAP (Fin r → ℤ) r),
        P.size ≤ s ∧
          K = {x : ℝ | ∃ ν ∈ P.image, x = ∑ j : Fin r, (ν j : ℝ) * h j} := Iff.rfl

/-- `{0}` belongs to $\mathcal{P}_{r,s}$ whenever $s \ge 1$. -/
theorem isGAPProj_singleton_zero (r : ℕ) {s : ℕ} (hs : 0 < s) : IsGAPProj r s {0} := by
  let P : SymmGAP (Fin r → ℤ) r :=
    { dims := fun _ ↦ 1 / 2
      dims_pos := fun _ ↦ by norm_num
      gen := fun _ ↦ 0 }
  have hP_img : P.image = {0} := by
    ext ν
    simp only [SymmGAP.mem_image_iff, P, smul_zero, Finset.sum_const_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, P.zero_mem_box, h.symm⟩⟩
  refine ⟨0, P, by rw [SymmGAP.size_def, hP_img, Set.ncard_singleton]; omega, ?_⟩
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, hP_img, PiLp.zero_apply, mul_zero,
    Finset.sum_const_zero]
  exact ⟨fun h ↦ ⟨0, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- Any rank-$l$ ($l \le r$) symmetric GAP in $\mathbb{Z}^r$ of size $\le s$ projects to an
element of $\mathcal{P}_{r,s}$. -/
theorem isGAPProj_of_le_rank {l r s : ℕ} (hlr : l ≤ r) (h : EuclideanSpace ℝ (Fin r))
    (P : SymmGAP (Fin r → ℤ) l) (hsize : P.size ≤ s) :
    IsGAPProj r s {x : ℝ | ∃ ν ∈ P.image, x = ∑ j : Fin r, (ν j : ℝ) * h j} := by
  let P' : SymmGAP (Fin r → ℤ) r :=
    { dims := fun j ↦ if hj : (j : ℕ) < l then P.dims ⟨j, hj⟩ else 1 / 2
      dims_pos := fun j ↦ by
        split_ifs
        · exact P.dims_pos _
        · norm_num
      gen := fun j ↦ if hj : (j : ℕ) < l then P.gen ⟨j, hj⟩ else 0 }
  have hP'_img : P'.image = P.image := by
    ext ν
    simp only [SymmGAP.mem_image_iff, SymmGAP.mem_box_iff]
    constructor
    · rintro ⟨m, hm, rfl⟩
      refine ⟨fun j ↦ m (Fin.castLE hlr j), fun j ↦ ?_, ?_⟩
      · simpa [P', j.isLt] using hm (Fin.castLE hlr j)
      · symm
        have hstep : ∀ j : Fin r, m j • P'.gen j =
            if hj : (j : ℕ) < l then m (Fin.castLE hlr ⟨j, hj⟩) • P.gen ⟨j, hj⟩ else 0 := fun j ↦ by
          dsimp only [P']; split_ifs <;> simp
        simp_rw [hstep]
        exact fin_sum_restrict hlr (fun j : Fin l ↦ m (Fin.castLE hlr j) • P.gen j)
    · rintro ⟨m, hm, rfl⟩
      let m' : Fin r → ℤ := fun j ↦ if hj : (j : ℕ) < l then m ⟨j, hj⟩ else 0
      refine ⟨m', fun j ↦ ?_, ?_⟩
      · dsimp only [m', P']
        split_ifs with hj
        · exact hm ⟨j, hj⟩
        · constructor <;> norm_num
      · have hstep : ∀ j : Fin r, m' j • P'.gen j =
            if hj : (j : ℕ) < l then m ⟨j, hj⟩ • P.gen ⟨j, hj⟩ else 0 := fun j ↦ by
          dsimp only [m', P']; split_ifs <;> simp
        simp_rw [hstep]
        exact fin_sum_restrict hlr (fun j : Fin l ↦ m j • P.gen j)
  exact ⟨h, P', by rw [SymmGAP.size_def, hP'_img]; exact hsize, by simp [hP'_img]⟩

/-- Every set in $\mathcal{P}_{r,s}$ is finite. -/
theorem IsGAPProj.finite {r s : ℕ} {K : Set ℝ} (hK : IsGAPProj r s K) : K.Finite := by
  obtain ⟨h, P, _, rfl⟩ := hK
  have heq : {x : ℝ | ∃ ν ∈ P.image, x = ∑ j : Fin r, (ν j : ℝ) * h j} =
      (fun ν : Fin r → ℤ ↦ ∑ j : Fin r, (ν j : ℝ) * h j) '' P.image := by
    ext x; simp [eq_comm]
  rw [heq]
  exact P.finite_image.image _

/-- Zero belongs to every set in $\mathcal{P}_{r,s}$. -/
theorem IsGAPProj.zero_mem {r s : ℕ} {K : Set ℝ} (hK : IsGAPProj r s K) : (0 : ℝ) ∈ K := by
  obtain ⟨h, P, _, rfl⟩ := hK
  exact ⟨0, P.zero_mem_image, by simp⟩

/-- Every set in $\mathcal{P}_{r,s}$ is symmetric under negation. -/
theorem IsGAPProj.neg_mem {r s : ℕ} {K : Set ℝ} (hK : IsGAPProj r s K) {x : ℝ} (hx : x ∈ K) :
    -x ∈ K := by
  obtain ⟨h, P, _, rfl⟩ := hK
  obtain ⟨ν, hν, rfl⟩ := hx
  exact ⟨-ν, P.neg_mem_image hν, by simp [Finset.sum_neg_distrib]⟩

/-- Monotonicity of `IsGAPProj` in `s`. -/
theorem IsGAPProj.mono_s {r s₁ s₂ : ℕ} {K : Set ℝ} (hs : s₁ ≤ s₂) (hK : IsGAPProj r s₁ K) :
    IsGAPProj r s₂ K := by
  obtain ⟨h, P, h1, h2⟩ := hK
  exact ⟨h, P, h1.trans hs, h2⟩

/-- Zaitsev's GAP tail functional $\gamma_{r,s}(W, \tau) = \inf_{K \in \mathcal{P}_{r,s}}
W(\mathbb{R} \setminus [K]_\tau)$. -/
def arakGamma (r s : ℕ) (W : Measure ℝ) (τ : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ K : Set ℝ, IsGAPProj r s K ∧ x = W.real (closedNhbd K τ)ᶜ}

/-- Definitional unfolding of `ProbabilityTheory.arakGamma`. -/
theorem arakGamma_def (r s : ℕ) (W : Measure ℝ) (τ : ℝ) :
    arakGamma r s W τ =
      sInf {x : ℝ | ∃ K : Set ℝ, IsGAPProj r s K ∧ x = W.real (closedNhbd K τ)ᶜ} := rfl

/-- `arakGamma r s W τ` is always nonnegative. -/
theorem arakGamma_nonneg (r s : ℕ) (W : Measure ℝ) (τ : ℝ) : 0 ≤ arakGamma r s W τ :=
  Real.sInf_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ measureReal_nonneg

/-- Any `K ∈ P_{r,s}` upper-bounds `arakGamma r s W τ`. -/
theorem arakGamma_le_of_isGAPProj {r s : ℕ} {K : Set ℝ} (hK : IsGAPProj r s K)
    (W : Measure ℝ) (τ : ℝ) :
    arakGamma r s W τ ≤ W.real (closedNhbd K τ)ᶜ :=
  csInf_le ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ measureReal_nonneg⟩ ⟨K, hK, rfl⟩

/-- Antitonicity of `arakGamma` in `s`. -/
theorem arakGamma_anti_s (r : ℕ) {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂)
    (W : Measure ℝ) (τ : ℝ) :
    arakGamma r s₂ W τ ≤ arakGamma r s₁ W τ := by
  refine csInf_le_csInf ⟨0, fun _ ⟨_, _, hx⟩ ↦ hx ▸ measureReal_nonneg⟩
    ⟨_, {0}, isGAPProj_singleton_zero r hs₁, rfl⟩ ?_
  rintro x ⟨K, hK, rfl⟩
  exact ⟨K, hK.mono_s hs, rfl⟩

/-- Antitonicity of `arakGamma` in `τ`. -/
theorem arakGamma_anti_tau (r : ℕ) {s : ℕ} (hs : 0 < s) (W : Measure ℝ) [IsFiniteMeasure W]
    {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    arakGamma r s W τ₂ ≤ arakGamma r s W τ₁ := by
  refine le_csInf ⟨_, {0}, isGAPProj_singleton_zero r hs, rfl⟩ ?_
  rintro x ⟨K, hK, rfl⟩
  exact (arakGamma_le_of_isGAPProj hK W τ₂).trans
    (measureReal_mono (Set.compl_subset_compl.mpr (closedNhbd_mono_radius K hτ))
      (measure_ne_top W _))

end ArakSets

end ProbabilityTheory
