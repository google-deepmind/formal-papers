/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Function.DependsOn

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Junta-Degree Functions and Group-Valued Junta Polynomials

This module develops the algebraic theory of `d`-juntas and junta-degree-`d` functions from finite
product grids `(∀ i : ι, S i)` into arbitrary additive abelian groups `G`, together with the unique
Kronecker-delta junta-polynomial expansion on `(ι → ZMod s) → G` and a group-valued Schwartz–Zippel
non-roots lower bound, all strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Coding.IsJunta`: a function `f : (∀ i : ι, S i) → G` is a `d`-junta if it depends on at
  most `d` coordinates (`∃ J : Finset ι, J.card ≤ d ∧ DependsOn f J`).
- `PaperLib.Coding.juntaSubgroup`, `PaperLib.Coding.HasJuntaDegreeLE`,
  `PaperLib.Coding.juntaDegree`: the additive subgroup of functions of junta-degree at most `d`
  (sums of `d`-juntas into `G`) and the minimum junta-degree of `f`.
- `PaperLib.Coding.zmodSupport`, `PaperLib.Coding.zmodWeight`, `PaperLib.Coding.kroneckerZMod`,
  `PaperLib.Coding.juntaMonomial`, `PaperLib.Coding.evalJuntaPoly`,
  `PaperLib.Coding.juntaPolyCoeff`: Kronecker-delta junta monomials, degree-`≤ d` junta-polynomial
  evaluation, and explicit Möbius-inversion coefficients on `(ι → ZMod s) → G`.

## Main results

- `PaperLib.Coding.hasJuntaDegreeLE_iff_exists_sum`: on a finite index set `ι`, `HasJuntaDegreeLE d
  f` holds iff `f` decomposes as a sum of functions depending on subsets `J ⊆ ι` of size `≤ d`.
- `PaperLib.Coding.HasJuntaDegreeLE.comp_subst`: junta-degree `≤ d` is preserved under arbitrary
  coordinate reindexing and per-coordinate maps `y ↦ f (fun i ↦ π i (y (σ i)))`.
- `PaperLib.Coding.evalJuntaPoly_juntaPolyCoeff`,
  `PaperLib.Coding.hasJuntaDegreeLE_iff_exists_juntaPoly`,
  `PaperLib.Coding.evalJuntaPoly_eq_iff`: existence and uniqueness of the degree-`≤ d`
  junta-polynomial representation for every junta-degree-`d` function `(ι → ZMod s) → G`.
- `PaperLib.Coding.pow_sub_le_card_nonroots_evalJuntaPoly`: every nonzero degree-`≤ d`
  junta-polynomial `(ι → ZMod s) → G` has at least `s ^ (Fintype.card ι - d)` non-roots.

## References

- E. Blais, J. Brody, and K. Matulef, *Property testing lower bounds via communication complexity*,
  Computational Complexity **21** (2012), no. 2, 311–358, doi:10.1007/s00037-012-0040-x.
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014),
  doi:10.1017/CBO9781139814782.
* Prashanth Amireddy, Srikanth Srinivasan, Madhu Sudan, *Low-Degree Testing Over Grids*,
  arXiv:2305.04983 (2023) (source licensed under CC BY 4.0).

## Tags

junta degree, junta polynomial, Schwartz-Zippel lemma, Möbius inversion, low-degree interpolation
-/

public section

noncomputable section

open Finset Function
open scoped BigOperators

namespace PaperLib.Coding

universe u v w

/-! ### 1. `d`-Juntas and Junta-Degree-`d` Functions over Arbitrary Product Grids -/

section GeneralGrid

/-- A function `f : (∀ i : ι, S i) → G` is a `d`-junta if there exists a finite coordinate subset
`J : Finset ι` of cardinality at most `d` such that `f` depends only on coordinates in `J`. -/
@[expose]
def IsJunta {ι : Type u} {S : ι → Type v} {G : Type w}
    (d : ℕ) (f : (∀ i, S i) → G) : Prop :=
  ∃ J : Finset ι, J.card ≤ d ∧ DependsOn f (J : Set ι)

/-- Monotonicity of `IsJunta` in the degree bound `d`. -/
theorem IsJunta.mono {ι : Type u} {S : ι → Type v} {G : Type w}
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : (∀ i, S i) → G} (hf : IsJunta d₁ f) :
    IsJunta d₂ f := by
  obtain ⟨J, hJ, hdep⟩ := hf
  exact ⟨J, hJ.trans hd, hdep⟩

/-- A `0`-junta is constant across all inputs. -/
theorem isJunta_zero_iff {ι : Type u} {S : ι → Type v} {G : Type w}
    (f : (∀ i, S i) → G) :
    IsJunta 0 f ↔ ∀ x y, f x = f y := by
  constructor
  · rintro ⟨J, hJ, hdep⟩ x y
    have hJ0 : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)
    subst hJ0
    exact hdep fun i hi ↦ by simp at hi
  · intro hconst
    exact ⟨∅, Nat.zero_le 0, fun x y _ ↦ hconst x y⟩

/-- Post-composition with any map `φ : G → H` preserves being a `d`-junta. -/
theorem IsJunta.comp_left {ι : Type u} {S : ι → Type v} {G : Type w} {H : Type*}
    {d : ℕ} {f : (∀ i, S i) → G} (φ : G → H) (hf : IsJunta d f) :
    IsJunta d (φ ∘ f) := by
  obtain ⟨J, hJ, hdep⟩ := hf
  exact ⟨J, hJ, fun x y hxy ↦ congrArg φ (hdep hxy)⟩

/-- Coordinate substitution `y ↦ f (fun i ↦ π i (y (σ i)))` preserves being a `d`-junta. -/
theorem IsJunta.comp_subst {ι : Type u} {S : ι → Type v} {G : Type w}
    {κ : Type*} {T : κ → Type*}
    {d : ℕ} {f : (∀ i, S i) → G} (σ : ι → κ) (π : ∀ i, T (σ i) → S i)
    (hf : IsJunta d f) :
    IsJunta d (fun y : ∀ k, T k ↦ f (fun i ↦ π i (y (σ i)))) := by
  classical
  obtain ⟨J, hJ, hdep⟩ := hf
  refine ⟨J.image σ, Finset.card_image_le.trans hJ, fun y₁ y₂ hy ↦ hdep fun i hi ↦ ?_⟩
  have hmem : σ i ∈ (J.image σ : Set κ) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem σ (Finset.mem_coe.mp hi))
  rw [hy (σ i) hmem]

/-- The additive subgroup of functions `(∀ i : ι, S i) → G` generated by `d`-juntas. -/
@[expose]
def juntaSubgroup (ι : Type u) (S : ι → Type v) (G : Type w) [AddCommGroup G] (d : ℕ) :
    AddSubgroup ((∀ i, S i) → G) :=
  AddSubgroup.closure {f | IsJunta d f}

/-- A function `f : (∀ i : ι, S i) → G` into an additive abelian group `G` has junta-degree at most
`d` if it lies in the additive subgroup generated by `d`-juntas. -/
@[expose]
def HasJuntaDegreeLE {ι : Type u} {S : ι → Type v} {G : Type w} [AddCommGroup G]
    (d : ℕ) (f : (∀ i, S i) → G) : Prop :=
  f ∈ juntaSubgroup ι S G d

/-- Every `d`-junta has junta-degree at most `d`. -/
theorem HasJuntaDegreeLE.of_isJunta {ι : Type u} {S : ι → Type v} {G : Type w} [AddCommGroup G]
    {d : ℕ} {f : (∀ i, S i) → G} (hf : IsJunta d f) :
    HasJuntaDegreeLE d f :=
  AddSubgroup.subset_closure hf

/-- The zero function has junta-degree at most `d`. -/
theorem HasJuntaDegreeLE.zero {ι : Type u} {S : ι → Type v} {G : Type w} [AddCommGroup G]
    (d : ℕ) : HasJuntaDegreeLE d (0 : (∀ i, S i) → G) :=
  (juntaSubgroup ι S G d).zero_mem

/-- Any constant function has junta-degree at most `d`. -/
theorem HasJuntaDegreeLE.const {ι : Type u} {S : ι → Type v} {G : Type w} [AddCommGroup G]
    (d : ℕ) (c : G) : HasJuntaDegreeLE d (fun _ : (∀ i, S i) ↦ c) :=
  HasJuntaDegreeLE.of_isJunta ⟨∅, Nat.zero_le d, fun _ _ _ ↦ rfl⟩

/-- Junta-degree at most `d` is closed under addition. -/
theorem HasJuntaDegreeLE.add {ι : Type u} {S : ι → Type v} {G : Type w} [AddCommGroup G]
    {d : ℕ} {f₁ f₂ : (∀ i, S i) → G}
    (hf₁ : HasJuntaDegreeLE d f₁) (hf₂ : HasJuntaDegreeLE d f₂) :
    HasJuntaDegreeLE d (f₁ + f₂) :=
  (juntaSubgroup ι S G d).add_mem hf₁ hf₂

/-- Junta-degree at most `d` is closed under negation. -/
theorem HasJuntaDegreeLE.neg {ι : Type u} {S : ι → Type v} {G : Type w} [AddCommGroup G]
    {d : ℕ} {f : (∀ i, S i) → G} (hf : HasJuntaDegreeLE d f) :
    HasJuntaDegreeLE d (-f) :=
  (juntaSubgroup ι S G d).neg_mem hf

/-- Junta-degree at most `d` is closed under subtraction. -/
theorem HasJuntaDegreeLE.sub {ι : Type u} {S : ι → Type v} {G : Type w} [AddCommGroup G]
    {d : ℕ} {f₁ f₂ : (∀ i, S i) → G}
    (hf₁ : HasJuntaDegreeLE d f₁) (hf₂ : HasJuntaDegreeLE d f₂) :
    HasJuntaDegreeLE d (f₁ - f₂) :=
  (juntaSubgroup ι S G d).sub_mem hf₁ hf₂

/-- Junta-degree at most `d` is closed under integer scalar multiplication `m • f`. -/
theorem HasJuntaDegreeLE.zsmul {ι : Type u} {S : ι → Type v} {G : Type w} [AddCommGroup G]
    {d : ℕ} (m : ℤ) {f : (∀ i, S i) → G} (hf : HasJuntaDegreeLE d f) :
    HasJuntaDegreeLE d (m • f) :=
  (juntaSubgroup ι S G d).zsmul_mem hf m

/-- Junta-degree at most `d` is closed under finite sums. -/
theorem HasJuntaDegreeLE.sum {ι : Type u} {S : ι → Type v} {G : Type w} [AddCommGroup G]
    {α : Type*} {d : ℕ} (s : Finset α) (g : α → (∀ i, S i) → G)
    (hg : ∀ a ∈ s, HasJuntaDegreeLE d (g a)) :
    HasJuntaDegreeLE d (∑ a ∈ s, g a) :=
  (juntaSubgroup ι S G d).sum_mem hg

/-- Monotonicity of `HasJuntaDegreeLE` in `d`. -/
theorem HasJuntaDegreeLE.mono {ι : Type u} {S : ι → Type v} {G : Type w} [AddCommGroup G]
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : (∀ i, S i) → G} (hf : HasJuntaDegreeLE d₁ f) :
    HasJuntaDegreeLE d₂ f :=
  AddSubgroup.closure_mono (fun _ hg ↦ IsJunta.mono hd hg) hf

/-- Post-composition with an additive group homomorphism `φ : G →+ H` preserves junta-degree `≤ d`.
-/
theorem HasJuntaDegreeLE.comp_addMonoidHom {ι : Type u} {S : ι → Type v}
    {G : Type w} {H : Type*} [AddCommGroup G] [AddCommGroup H]
    {d : ℕ} {f : (∀ i, S i) → G} (φ : G →+ H) (hf : HasJuntaDegreeLE d f) :
    HasJuntaDegreeLE d (φ ∘ f) := by
  refine AddSubgroup.closure_induction
    (k := {f | IsJunta d f})
    (p := fun g _ ↦ HasJuntaDegreeLE d (φ ∘ g))
    (fun g hg ↦ HasJuntaDegreeLE.of_isJunta (IsJunta.comp_left φ hg))
    (by
      have h0 : φ ∘ (0 : (∀ i, S i) → G) = 0 := by ext x; simp
      rw [h0]; exact HasJuntaDegreeLE.zero d)
    (fun g₁ g₂ _ _ ih₁ ih₂ ↦ by
      have hadd : φ ∘ (g₁ + g₂) = (φ ∘ g₁) + (φ ∘ g₂) := by ext x; simp
      rw [hadd]; exact ih₁.add ih₂)
    (fun g _ ih ↦ by
      have hneg : φ ∘ (-g) = -(φ ∘ g) := by ext x; simp
      rw [hneg]; exact ih.neg)
    hf

/-- Coordinate substitution `y ↦ f (fun i ↦ π i (y (σ i)))` preserves junta-degree `≤ d`. -/
theorem HasJuntaDegreeLE.comp_subst {ι : Type u} {S : ι → Type v} {G : Type w} [AddCommGroup G]
    {κ : Type*} {T : κ → Type*}
    {d : ℕ} {f : (∀ i, S i) → G} (σ : ι → κ) (π : ∀ i, T (σ i) → S i)
    (hf : HasJuntaDegreeLE d f) :
    HasJuntaDegreeLE d (fun y : ∀ k, T k ↦ f (fun i ↦ π i (y (σ i)))) := by
  refine AddSubgroup.closure_induction
    (k := {f | IsJunta d f})
    (p := fun g _ ↦ HasJuntaDegreeLE d (fun y : ∀ k, T k ↦ g (fun i ↦ π i (y (σ i)))))
    (fun g hg ↦ HasJuntaDegreeLE.of_isJunta (IsJunta.comp_subst σ π hg))
    (HasJuntaDegreeLE.zero d)
    (fun g₁ g₂ _ _ ih₁ ih₂ ↦ ih₁.add ih₂)
    (fun g _ ih ↦ ih.neg)
    hf

/-- On a finite coordinate set `ι`, `HasJuntaDegreeLE d f` holds if and only if `f` is a sum over
all subsets `J : Finset ι` of size `≤ d` of functions `g J` depending only on `J`. -/
theorem hasJuntaDegreeLE_iff_exists_sum {ι : Type u} {S : ι → Type v} {G : Type w}
    [Fintype ι] [AddCommGroup G] (d : ℕ) (f : (∀ i, S i) → G) :
    HasJuntaDegreeLE d f ↔
      ∃ g : Finset ι → (∀ i, S i) → G,
        (∀ J : Finset ι, J.card ≤ d → DependsOn (g J) (J : Set ι)) ∧
        f = ∑ J ∈ Finset.univ.filter (fun J : Finset ι ↦ J.card ≤ d), g J := by
  classical
  let Dset : Finset (Finset ι) := Finset.univ.filter fun J : Finset ι ↦ J.card ≤ d
  constructor
  · intro hf
    refine AddSubgroup.closure_induction
      (k := {f | IsJunta d f})
      (p := fun h _ ↦ ∃ g : Finset ι → (∀ i, S i) → G,
        (∀ J : Finset ι, J.card ≤ d → DependsOn (g J) (J : Set ι)) ∧
        h = ∑ J ∈ Dset, g J)
      (fun h hh ↦ ?_)
      ⟨fun _ ↦ 0, fun _ _ _ _ _ ↦ rfl, by simp⟩
      (fun h₁ h₂ _ _ ⟨g₁, hg₁, heq₁⟩ ⟨g₂, hg₂, heq₂⟩ ↦ ?_)
      (fun h _ ⟨g, hg, heq⟩ ↦ ?_)
      hf
    · rcases hh with ⟨J₀, hJ₀, hdep⟩
      refine ⟨fun J ↦ if J = J₀ then h else 0, fun J _ ↦ ?_, ?_⟩
      · by_cases hJJ₀ : J = J₀
        · subst hJJ₀; simpa using hdep
        · simp only [hJJ₀, ↓reduceIte]; intro _ _ _; rfl
      · have hmem : J₀ ∈ Dset := Finset.mem_filter.mpr ⟨Finset.mem_univ J₀, hJ₀⟩
        rw [Finset.sum_ite_eq' Dset J₀ (fun _ ↦ h)]
        simp [hmem]
    · refine ⟨fun J ↦ g₁ J + g₂ J, fun J hJ x y hxy ↦ ?_, ?_⟩
      · simp [hg₁ J hJ hxy, hg₂ J hJ hxy]
      · rw [heq₁, heq₂, ← Finset.sum_add_distrib]
    · refine ⟨fun J ↦ -g J, fun J hJ x y hxy ↦ ?_, ?_⟩
      · simp [hg J hJ hxy]
      · rw [heq, Finset.sum_neg_distrib]
  · rintro ⟨g, hg, rfl⟩
    refine HasJuntaDegreeLE.sum Dset g fun J hJ ↦ ?_
    have hJd : J.card ≤ d := (Finset.mem_filter.mp hJ).2
    exact HasJuntaDegreeLE.of_isJunta ⟨J, hJd, hg J hJd⟩

/-- Every function on a finite coordinate set `ι` has junta-degree at most `Fintype.card ι`. -/
theorem hasJuntaDegreeLE_card {ι : Type u} {S : ι → Type v} {G : Type w}
    [Fintype ι] [AddCommGroup G] (f : (∀ i, S i) → G) :
    HasJuntaDegreeLE (Fintype.card ι) f := by
  refine HasJuntaDegreeLE.of_isJunta ⟨Finset.univ, le_rfl, fun x y hxy ↦ ?_⟩
  congr 1
  ext i
  exact hxy i (Finset.mem_coe.mpr (Finset.mem_univ i))

/-- A function has junta-degree `0` iff it is constant. -/
theorem hasJuntaDegreeLE_zero_iff {ι : Type u} {S : ι → Type v} {G : Type w}
    [AddCommGroup G] (f : (∀ i, S i) → G) :
    HasJuntaDegreeLE 0 f ↔ ∀ x y, f x = f y := by
  constructor
  · intro hf
    refine AddSubgroup.closure_induction
      (k := {f | IsJunta 0 f})
      (p := fun g _ ↦ ∀ x y, g x = g y)
      (fun g hg ↦ (isJunta_zero_iff g).mp hg)
      (fun _ _ ↦ rfl)
      (fun g₁ g₂ _ _ ih₁ ih₂ x y ↦ by simp [ih₁ x y, ih₂ x y])
      (fun g _ ih x y ↦ by simp [ih x y])
      hf
  · intro hconst
    exact HasJuntaDegreeLE.of_isJunta ((isJunta_zero_iff f).mpr hconst)

private lemma exists_hasJuntaDegreeLE {ι : Type u} {S : ι → Type v} {G : Type w}
    [Finite ι] [AddCommGroup G] (f : (∀ i, S i) → G) :
    ∃ d : ℕ, HasJuntaDegreeLE d f := by
  cases nonempty_fintype ι
  exact ⟨Fintype.card ι, hasJuntaDegreeLE_card f⟩

/-- The minimum junta-degree of a function `f : (∀ i : ι, S i) → G` on a finite coordinate set `ι`.
-/
def juntaDegree {ι : Type u} {S : ι → Type v} {G : Type w}
    [Fintype ι] [AddCommGroup G] (f : (∀ i, S i) → G) : ℕ :=
  by classical exact Nat.find (exists_hasJuntaDegreeLE f)

/-- `f` has junta-degree at most `juntaDegree f`. -/
theorem hasJuntaDegreeLE_juntaDegree {ι : Type u} {S : ι → Type v} {G : Type w}
    [Fintype ι] [AddCommGroup G] (f : (∀ i, S i) → G) :
    HasJuntaDegreeLE (juntaDegree f) f := by
  classical
  unfold juntaDegree
  exact Nat.find_spec (exists_hasJuntaDegreeLE f)

/-- `juntaDegree f ≤ d` if and only if `HasJuntaDegreeLE d f`. -/
theorem juntaDegree_le_iff {ι : Type u} {S : ι → Type v} {G : Type w}
    [Fintype ι] [AddCommGroup G] (f : (∀ i, S i) → G) (d : ℕ) :
    juntaDegree f ≤ d ↔ HasJuntaDegreeLE d f := by
  classical
  constructor
  · intro hle
    exact (hasJuntaDegreeLE_juntaDegree f).mono hle
  · intro hd
    unfold juntaDegree
    exact Nat.find_min' (exists_hasJuntaDegreeLE f) hd

/-- The zero function has `juntaDegree 0 = 0`. -/
@[simp]
theorem juntaDegree_zero {ι : Type u} {S : ι → Type v} {G : Type w}
    [Fintype ι] [AddCommGroup G] :
    juntaDegree (0 : (∀ i, S i) → G) = 0 := by
  rw [← Nat.le_zero, juntaDegree_le_iff]
  exact HasJuntaDegreeLE.zero 0

end GeneralGrid

/-! ### 2. Junta Polynomials over `ZMod s`, Möbius Inversion, and Non-Roots Lower Bound -/

section JuntaPolynomial

/-- Support `{i ∈ ι | a i ≠ 0}` of a tuple `a : ι → ZMod s`. -/
def zmodSupport {ι : Type u} {s : ℕ} [Fintype ι]
    (a : ι → ZMod s) : Finset ι :=
  Finset.univ.filter fun i ↦ a i ≠ 0

/-- Hamming weight `#a = |{i ∈ ι | a i ≠ 0}|` of `a : ι → ZMod s`. -/
@[expose]
def zmodWeight {ι : Type u} {s : ℕ} [Fintype ι]
    (a : ι → ZMod s) : ℕ :=
  (zmodSupport a).card

@[simp]
theorem mem_zmodSupport {ι : Type u} {s : ℕ} [Fintype ι]
    {a : ι → ZMod s} {i : ι} :
    i ∈ zmodSupport a ↔ a i ≠ 0 := by
  simp [zmodSupport]

@[simp]
theorem zmodWeight_zero {ι : Type u} {s : ℕ} [Fintype ι] :
    zmodWeight (0 : ι → ZMod s) = 0 := by
  simp [zmodWeight, zmodSupport]

/-- `zmodWeight a` equals the cardinality of `{i : ι | a i ≠ 0}`. -/
theorem zmodWeight_eq_card_filter {ι : Type u} {s : ℕ} [Fintype ι]
    (a : ι → ZMod s) :
    zmodWeight a = (Finset.univ.filter fun i : ι ↦ a i ≠ 0).card := by
  unfold zmodWeight zmodSupport; rfl

/-- Integer-valued Kronecker delta `δ_b(y) ∈ {0, 1}` on `ZMod s`. -/
def kroneckerZMod {s : ℕ} (b y : ZMod s) : ℤ :=
  if y = b then 1 else 0

@[simp]
theorem kroneckerZMod_self {s : ℕ} (b : ZMod s) :
    kroneckerZMod b b = 1 := by
  simp [kroneckerZMod]

/-- `kroneckerZMod b y = 1` when `y = b`. -/
theorem kroneckerZMod_eq_one_of_eq {s : ℕ} {b y : ZMod s} (h : y = b) :
    kroneckerZMod b y = 1 :=
  h ▸ kroneckerZMod_self b

/-- `kroneckerZMod b y = 0` when `y ≠ b`. -/
theorem kroneckerZMod_eq_zero_of_ne {s : ℕ} {b y : ZMod s} (h : y ≠ b) :
    kroneckerZMod b y = 0 := by
  simp [kroneckerZMod, h]

/-- Product identity for two Kronecker deltas at the same input `y`. -/
theorem kroneckerZMod_mul {s : ℕ} (b c y : ZMod s) :
    kroneckerZMod b y * kroneckerZMod c y = if b = c then kroneckerZMod b y else 0 := by
  by_cases hbc : b = c
  · subst hbc
    by_cases hy : y = b <;> simp [kroneckerZMod, hy]
  · by_cases hy : y = b
    · subst hy
      simp [kroneckerZMod, hbc]
    · simp [kroneckerZMod, hbc, hy]

/-- Standard junta monomial `M_a(x) = ∏_{i : a_i ≠ 0} δ_{a_i}(x_i) ∈ {0, 1}` on `ι → ZMod s`. -/
def juntaMonomial {ι : Type u} {s : ℕ} [Fintype ι]
    (a x : ι → ZMod s) : ℤ :=
  ∏ i ∈ zmodSupport a, kroneckerZMod (a i) (x i)

/-- `juntaMonomial a x` equals `1` if `x i = a i` on `zmodSupport a` and `0` otherwise. -/
theorem juntaMonomial_eq_ite {ι : Type u} {s : ℕ} [Fintype ι]
    (a x : ι → ZMod s) :
    juntaMonomial a x = if ∀ i, a i ≠ 0 → x i = a i then 1 else 0 := by
  unfold juntaMonomial
  by_cases hall : ∀ i, a i ≠ 0 → x i = a i
  · simp only [eq_true hall, ↓reduceIte]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [mem_zmodSupport] at hi
    simp [kroneckerZMod, hall i hi]
  · simp only [eq_false hall, ↓reduceIte]
    push Not at hall
    obtain ⟨i₀, hi₀_ne, hxi₀⟩ := hall
    exact Finset.prod_eq_zero (mem_zmodSupport.mpr hi₀_ne) (by simp [kroneckerZMod, hxi₀])

/-- Restriction `a|_T` keeping coordinates in `T` and zeroing coordinates outside `T`. -/
private def restrictToFinset {ι : Type u} {s : ℕ} [DecidableEq ι]
    (a : ι → ZMod s) (T : Finset ι) : ι → ZMod s :=
  fun i ↦ if i ∈ T then a i else 0

private lemma zmodSupport_restrictToFinset {ι : Type u} {s : ℕ} [Fintype ι] [DecidableEq ι]
    (a : ι → ZMod s) {T : Finset ι} (hT : T ⊆ zmodSupport a) :
    zmodSupport (restrictToFinset a T) = T := by
  ext i
  simp only [mem_zmodSupport, restrictToFinset]
  by_cases hi : i ∈ T
  · simp [hi, mem_zmodSupport.mp (hT hi)]
  · simp [hi]

/-- Evaluate a degree-`≤ d` junta polynomial with coefficients `coeff : (ι → ZMod s) → G` at `x`. -/
def evalJuntaPoly {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [NeZero s] [AddCommGroup G]
    (d : ℕ) (coeff : (ι → ZMod s) → G) (x : ι → ZMod s) : G :=
  by classical exact
    ∑ a ∈ Finset.univ.filter (fun a : ι → ZMod s ↦ zmodWeight a ≤ d),
      juntaMonomial a x • coeff a

/-- Sum expansion of `evalJuntaPoly d coeff x` over `{a | zmodWeight a ≤ d}`. -/
theorem evalJuntaPoly_eq_sum {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G]
    (d : ℕ) (coeff : (ι → ZMod s) → G) (x : ι → ZMod s) :
    evalJuntaPoly d coeff x =
      ∑ a ∈ Finset.univ.filter (fun a : ι → ZMod s ↦ zmodWeight a ≤ d),
        juntaMonomial a x • coeff a := by
  unfold evalJuntaPoly
  convert rfl

/-- Evaluating `evalJuntaPoly d` on the zero coefficient table yields the zero function. -/
@[simp]
theorem evalJuntaPoly_zero_coeff {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [NeZero s] [AddCommGroup G] (d : ℕ) :
    evalJuntaPoly d (fun _ : ι → ZMod s ↦ (0 : G)) = 0 := by
  classical
  ext x
  simp [evalJuntaPoly_eq_sum]

/-- Explicit Möbius-inversion junta-polynomial coefficient of an arbitrary function
`f : (ι → ZMod s) → G` at `a : ι → ZMod s`. -/
def juntaPolyCoeff {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    (f : (ι → ZMod s) → G) (a : ι → ZMod s) : G :=
  ∑ T ∈ (zmodSupport a).powerset,
    ((-1 : ℤ) ^ ((zmodSupport a).card - T.card)) • f (restrictToFinset a T)

/-- Every junta polynomial of degree at most `d` has `HasJuntaDegreeLE d`. -/
theorem hasJuntaDegreeLE_evalJuntaPoly {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [NeZero s] [AddCommGroup G]
    (d : ℕ) (coeff : (ι → ZMod s) → G) :
    HasJuntaDegreeLE d (evalJuntaPoly d coeff) := by
  classical
  have hfun : evalJuntaPoly d coeff =
      ∑ a ∈ Finset.univ.filter (fun a : ι → ZMod s ↦ zmodWeight a ≤ d),
        fun x ↦ juntaMonomial a x • coeff a := by
    ext x
    simp [evalJuntaPoly_eq_sum]
  rw [hfun]
  refine HasJuntaDegreeLE.sum _ _ fun a ha ↦ ?_
  have had : (zmodSupport a).card ≤ d := (Finset.mem_filter.mp ha).2
  refine HasJuntaDegreeLE.of_isJunta ⟨zmodSupport a, had, fun x y hxy ↦ ?_⟩
  have hmon : juntaMonomial a x = juntaMonomial a y := by
    unfold juntaMonomial
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hxy i (Finset.mem_coe.mpr hi)]
  dsimp only
  rw [hmon]

/-- Boolean inclusion-exclusion: for any `A : Finset ι`, `∑_{T ⊆ A} (-1)^{|A| - |T|} = 1` if `A = ∅`
and `0` otherwise. -/
private lemma sum_powerset_neg_one_pow_sub {ι : Type u} [DecidableEq ι] (A : Finset ι) :
    ∑ T ∈ A.powerset, (-1 : ℤ) ^ (A.card - T.card) = if A = ∅ then 1 else 0 := by
  by_cases hA : A = ∅
  · subst hA; simp
  · simp only [hA, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hA
    let B := A.erase i₀
    have hA_eq : A = insert i₀ B := (Finset.insert_erase hi₀).symm
    have hi₀_not_B : i₀ ∉ B := Finset.notMem_erase i₀ A
    have hA_card : A.card = B.card + 1 := by
      rw [hA_eq, Finset.card_insert_of_notMem hi₀_not_B]
    rw [hA_eq, Finset.powerset_insert]
    have hdisj : Disjoint B.powerset (B.powerset.image (insert i₀)) := by
      rw [Finset.disjoint_left]
      intro T hT hmem
      rcases Finset.mem_image.mp hmem with ⟨S, _, rfl⟩
      exact hi₀_not_B (Finset.mem_powerset.mp hT (Finset.mem_insert_self i₀ S))
    rw [Finset.sum_union hdisj, Finset.sum_image (fun S₁ hS₁ S₂ hS₂ hEq ↦ by
      have h1 : i₀ ∉ S₁ := fun h ↦ hi₀_not_B (Finset.mem_powerset.mp hS₁ h)
      have h2 : i₀ ∉ S₂ := fun h ↦ hi₀_not_B (Finset.mem_powerset.mp hS₂ h)
      have := congrArg (fun X ↦ X.erase i₀) hEq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hSB : S.card ≤ B.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
    have hi₀_not_S : i₀ ∉ S := fun h ↦ hi₀_not_B (Finset.mem_powerset.mp hS h)
    have hcard_ins : (insert i₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hi₀_not_S
    have hsub1 : (insert i₀ B).card - S.card = (B.card - S.card) + 1 := by
      rw [Finset.card_insert_of_notMem hi₀_not_B]
      omega
    have hsub2 : (insert i₀ B).card - (insert i₀ S).card = B.card - S.card := by
      rw [Finset.card_insert_of_notMem hi₀_not_B, hcard_ins]
      omega
    rw [hsub1, hsub2, pow_succ]
    ring

/-- Full Möbius inversion on `ι → ZMod s`: every `f : (ι → ZMod s) → G` is recovered at every `x`
by `evalJuntaPoly (Fintype.card ι) (juntaPolyCoeff f) x = f x`. -/
theorem evalJuntaPoly_card_juntaPolyCoeff {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G]
    (f : (ι → ZMod s) → G) (x : ι → ZMod s) :
    evalJuntaPoly (Fintype.card ι) (juntaPolyCoeff f) x = f x := by
  have hfilter_univ :
      Finset.univ.filter (fun a : ι → ZMod s ↦ zmodWeight a ≤ Fintype.card ι) = Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.card_le_univ (zmodSupport a)
  rw [evalJuntaPoly_eq_sum, hfilter_univ]
  -- Only `a = restrictToFinset x S` for `S ⊆ zmodSupport x` have `juntaMonomial a x = 1`.
  have hbij_sum : ∑ a : ι → ZMod s, juntaMonomial a x • juntaPolyCoeff f a =
      ∑ S ∈ (zmodSupport x).powerset, juntaPolyCoeff f (restrictToFinset x S) := by
    symm
    have hinj : ∀ S₁ ∈ (zmodSupport x).powerset, ∀ S₂ ∈ (zmodSupport x).powerset,
        restrictToFinset x S₁ = restrictToFinset x S₂ → S₁ = S₂ := by
      intro S₁ hS₁ S₂ hS₂ hEq
      ext i
      by_cases hi₁ : i ∈ S₁
      · have hx_ne : x i ≠ 0 := mem_zmodSupport.mp (Finset.mem_powerset.mp hS₁ hi₁)
        have hval := congrFun hEq i
        simp only [restrictToFinset, hi₁, ↓reduceIte] at hval
        by_cases hi₂ : i ∈ S₂
        · simp [hi₁, hi₂]
        · simp only [hi₂, ↓reduceIte] at hval
          exact False.elim (hx_ne hval)
      · by_cases hi₂ : i ∈ S₂
        · have hx_ne : x i ≠ 0 := mem_zmodSupport.mp (Finset.mem_powerset.mp hS₂ hi₂)
          have hval := congrFun hEq i
          simp only [restrictToFinset, hi₁, hi₂, ↓reduceIte] at hval
          exact False.elim (hx_ne hval.symm)
        · simp [hi₁, hi₂]
    calc ∑ S ∈ (zmodSupport x).powerset, juntaPolyCoeff f (restrictToFinset x S)
      _ = ∑ S ∈ (zmodSupport x).powerset,
            juntaMonomial (restrictToFinset x S) x • juntaPolyCoeff f (restrictToFinset x S) := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          have hall : ∀ i, restrictToFinset x S i ≠ 0 → x i = restrictToFinset x S i := by
            intro i hi
            simp only [restrictToFinset] at hi ⊢
            by_cases hiS : i ∈ S
            · simp [hiS]
            · simp [hiS] at hi
          rw [juntaMonomial_eq_ite]
          simp only [eq_true hall, ↓reduceIte, one_smul]
      _ = ∑ a ∈ (zmodSupport x).powerset.image (restrictToFinset x),
            juntaMonomial a x • juntaPolyCoeff f a :=
          (Finset.sum_image (f := fun a ↦ juntaMonomial a x • juntaPolyCoeff f a) hinj).symm
      _ = ∑ a : ι → ZMod s, juntaMonomial a x • juntaPolyCoeff f a := by
          refine Finset.sum_subset (Finset.subset_univ _) fun a _ hnot ↦ ?_
          rw [juntaMonomial_eq_ite]
          by_cases hall : ∀ i, a i ≠ 0 → x i = a i
          · exfalso
            apply hnot
            refine Finset.mem_image.mpr ⟨zmodSupport a, Finset.mem_powerset.mpr fun i hi ↦ ?_, ?_⟩
            · rw [mem_zmodSupport] at hi ⊢
              rw [hall i hi]; exact hi
            · ext i
              simp only [restrictToFinset, mem_zmodSupport]
              by_cases hai : a i ≠ 0
              · simp [hai, hall i hai]
              · push Not at hai
                simp [hai]
          · simp only [eq_false hall, ↓reduceIte, zero_smul]
  rw [hbij_sum]
  have hexpand' : ∑ S ∈ (zmodSupport x).powerset, juntaPolyCoeff f (restrictToFinset x S) =
      ∑ T ∈ (zmodSupport x).powerset,
        (∑ U ∈ ((zmodSupport x) \ T).powerset,
          (-1 : ℤ) ^ (((zmodSupport x) \ T).card - U.card)) •
          f (restrictToFinset x T) := by
    let X := zmodSupport x
    calc ∑ S ∈ X.powerset, juntaPolyCoeff f (restrictToFinset x S)
      _ = ∑ S ∈ X.powerset,
            ∑ T ∈ S.powerset,
              ((-1 : ℤ) ^ (S.card - T.card)) • f (restrictToFinset x T) := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          unfold juntaPolyCoeff
          rw [zmodSupport_restrictToFinset x (Finset.mem_powerset.mp hS)]
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hTS : T ⊆ S := Finset.mem_powerset.mp hT
          have hrest : restrictToFinset (restrictToFinset x S) T = restrictToFinset x T := by
            ext i; simp only [restrictToFinset]
            by_cases hiT : i ∈ T
            · simp [hiT, hTS hiT]
            · simp [hiT]
          rw [hrest]
      _ = ∑ p ∈ X.powerset.sigma (fun S ↦ S.powerset),
            ((-1 : ℤ) ^ (p.1.card - p.2.card)) • f (restrictToFinset x p.2) :=
          (Finset.sum_sigma X.powerset (fun S ↦ S.powerset)
            (fun p ↦ ((-1 : ℤ) ^ (p.1.card - p.2.card)) • f (restrictToFinset x p.2))).symm
      _ = ∑ q ∈ X.powerset.sigma (fun T ↦ (X \ T).powerset),
            ((-1 : ℤ) ^ ((X \ q.1).card - q.2.card)) • f (restrictToFinset x q.1) := by
          refine Finset.sum_bij
            (fun p _ ↦ ⟨p.2, X \ p.1⟩)
            (fun p hp ↦ ?_)
            (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
            (fun q hq ↦ ?_)
            (fun p hp ↦ ?_)
          · rcases Finset.mem_sigma.mp hp with ⟨hS, hT⟩
            have hSX : p.1 ⊆ X := Finset.mem_powerset.mp hS
            have hTS : p.2 ⊆ p.1 := Finset.mem_powerset.mp hT
            exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (hTS.trans hSX),
              Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff Subset.rfl hTS)⟩
          · rcases Finset.mem_sigma.mp hp₁ with ⟨hS₁, _⟩
            rcases Finset.mem_sigma.mp hp₂ with ⟨hS₂, _⟩
            have hSX₁ : p₁.1 ⊆ X := Finset.mem_powerset.mp hS₁
            have hSX₂ : p₂.1 ⊆ X := Finset.mem_powerset.mp hS₂
            have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst hEq
            have h3 : X \ p₁.1 = X \ p₂.1 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
            have h1 : p₁.1 = p₂.1 := by
              ext i
              constructor
              · intro hi₁
                by_contra hi₂
                have hmem : i ∈ X \ p₂.1 := Finset.mem_sdiff.mpr ⟨hSX₁ hi₁, hi₂⟩
                rw [← h3] at hmem
                exact (Finset.mem_sdiff.mp hmem).2 hi₁
              · intro hi₂
                by_contra hi₁
                have hmem : i ∈ X \ p₁.1 := Finset.mem_sdiff.mpr ⟨hSX₂ hi₂, hi₁⟩
                rw [h3] at hmem
                exact (Finset.mem_sdiff.mp hmem).2 hi₂
            exact Sigma.ext h1 (heq_of_eq h2)
          · rcases Finset.mem_sigma.mp hq with ⟨hT, hU⟩
            have hTX : q.1 ⊆ X := Finset.mem_powerset.mp hT
            have hUX : q.2 ⊆ X \ q.1 := Finset.mem_powerset.mp hU
            refine ⟨⟨X \ q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr sdiff_subset,
              Finset.mem_powerset.mpr ?_⟩, ?_⟩
            · intro i hiT
              exact Finset.mem_sdiff.mpr ⟨hTX hiT, fun hiU ↦
                (Finset.mem_sdiff.mp (hUX hiU)).2 hiT⟩
            · refine Sigma.ext rfl (heq_of_eq ?_)
              ext i
              have hUX' : q.2 ⊆ X := hUX.trans sdiff_subset
              by_cases hiU : i ∈ q.2
              · simp [hiU, hUX' hiU]
              · by_cases hiX : i ∈ X <;> simp [hiU, hiX]
          · rcases Finset.mem_sigma.mp hp with ⟨hS, hT⟩
            have hSX : p.1 ⊆ X := Finset.mem_powerset.mp hS
            have hTS : p.2 ⊆ p.1 := Finset.mem_powerset.mp hT
            have hcard : p.1.card - p.2.card = (X \ p.2).card - (X \ p.1).card := by
              have hc1 : (X \ p.2).card = X.card - p.2.card :=
                Finset.card_sdiff_of_subset (hTS.trans hSX)
              have hc2 : (X \ p.1).card = X.card - p.1.card :=
                Finset.card_sdiff_of_subset hSX
              have hle1 : p.1.card ≤ X.card := Finset.card_le_card hSX
              have hle2 : p.2.card ≤ p.1.card := Finset.card_le_card hTS
              omega
            rw [hcard]
      _ = ∑ T ∈ X.powerset,
            (∑ U ∈ (X \ T).powerset, (-1 : ℤ) ^ ((X \ T).card - U.card)) •
              f (restrictToFinset x T) := by
          rw [Finset.sum_sigma]
          refine Finset.sum_congr rfl fun T _ ↦ by
            dsimp only
            exact Finset.sum_smul.symm
  rw [hexpand']
  simp_rw [sum_powerset_neg_one_pow_sub]
  have hsingle : ∑ T ∈ (zmodSupport x).powerset,
      (if (zmodSupport x) \ T = ∅ then (1 : ℤ) else 0) • f (restrictToFinset x T) =
      f (restrictToFinset x (zmodSupport x)) := by
    rw [Finset.sum_eq_single (zmodSupport x)]
    · simp
    · intro T hT hne
      have hsub : T ⊆ zmodSupport x := Finset.mem_powerset.mp hT
      have hne_empty : (zmodSupport x) \ T ≠ ∅ := by
        intro hemp
        exact hne (Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      simp [hne_empty]
    · intro hnot
      exact False.elim (hnot (Finset.mem_powerset.mpr Subset.rfl))
  rw [hsingle]
  congr 1
  ext i
  simp only [restrictToFinset, mem_zmodSupport]
  by_cases hx : x i ≠ 0
  · simp [hx]
  · push Not at hx
    simp [hx]

/-- If `f` depends only on `J : Set ι`, then `juntaPolyCoeff f a = 0` whenever some coordinate
`i₀ ∉ J` satisfies `a i₀ ≠ 0`. -/
theorem juntaPolyCoeff_eq_zero_of_dependsOn {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    {f : (ι → ZMod s) → G} {J : Set ι} (hdep : DependsOn f J)
    {a : ι → ZMod s} {i₀ : ι} (hi₀J : i₀ ∉ J) (ha : a i₀ ≠ 0) :
    juntaPolyCoeff f a = 0 := by
  unfold juntaPolyCoeff
  have hi₀ : i₀ ∈ zmodSupport a := mem_zmodSupport.mpr ha
  let B := (zmodSupport a).erase i₀
  have hsupp_eq : zmodSupport a = insert i₀ B := (Finset.insert_erase hi₀).symm
  have hi₀_not_B : i₀ ∉ B := Finset.notMem_erase i₀ _
  rw [hsupp_eq, Finset.powerset_insert]
  have hdisj : Disjoint B.powerset (B.powerset.image (insert i₀)) := by
    rw [Finset.disjoint_left]
    intro T hT hmem
    rcases Finset.mem_image.mp hmem with ⟨S, _, rfl⟩
    exact hi₀_not_B (Finset.mem_powerset.mp hT (Finset.mem_insert_self i₀ S))
  rw [Finset.sum_union hdisj, Finset.sum_image (fun S₁ hS₁ S₂ hS₂ hEq ↦ by
    have h1 : i₀ ∉ S₁ := fun h ↦ hi₀_not_B (Finset.mem_powerset.mp hS₁ h)
    have h2 : i₀ ∉ S₂ := fun h ↦ hi₀_not_B (Finset.mem_powerset.mp hS₂ h)
    have := congrArg (fun X ↦ X.erase i₀) hEq
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hSB : S.card ≤ B.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
  have hi₀_not_S : i₀ ∉ S := fun h ↦ hi₀_not_B (Finset.mem_powerset.mp hS h)
  have hf_eq : f (restrictToFinset a (insert i₀ S)) = f (restrictToFinset a S) := by
    refine hdep fun j hj ↦ ?_
    have hji₀ : j ≠ i₀ := fun h ↦ hi₀J (h ▸ hj)
    simp [restrictToFinset, hji₀]
  have hsub1 : (insert i₀ B).card - S.card = (B.card - S.card) + 1 := by
    rw [Finset.card_insert_of_notMem hi₀_not_B]
    omega
  have hsub2 : (insert i₀ B).card - (insert i₀ S).card = B.card - S.card := by
    rw [Finset.card_insert_of_notMem hi₀_not_B, Finset.card_insert_of_notMem hi₀_not_S]
    omega
  rw [hf_eq, hsub1, hsub2, pow_succ, ← add_zsmul]
  have h0 : (-1 : ℤ) ^ (B.card - S.card) * (-1) + (-1 : ℤ) ^ (B.card - S.card) = 0 := by ring
  rw [h0, zero_zsmul]

/-- `juntaPolyCoeff` is additive in `f`. -/
theorem juntaPolyCoeff_add {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    (f₁ f₂ : (ι → ZMod s) → G) (a : ι → ZMod s) :
    juntaPolyCoeff (f₁ + f₂) a = juntaPolyCoeff f₁ a + juntaPolyCoeff f₂ a := by
  simp only [juntaPolyCoeff, Pi.add_apply, zsmul_add, Finset.sum_add_distrib]

/-- `juntaPolyCoeff` commutes with negation. -/
theorem juntaPolyCoeff_neg {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    (f : (ι → ZMod s) → G) (a : ι → ZMod s) :
    juntaPolyCoeff (-f) a = -juntaPolyCoeff f a := by
  simp only [juntaPolyCoeff, Pi.neg_apply, zsmul_neg, Finset.sum_neg_distrib]

/-- If `HasJuntaDegreeLE d f`, then `juntaPolyCoeff f a = 0` whenever `d < zmodWeight a`. -/
theorem juntaPolyCoeff_eq_zero_of_hasJuntaDegreeLE {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    {d : ℕ} {f : (ι → ZMod s) → G} (hf : HasJuntaDegreeLE d f)
    {a : ι → ZMod s} (ha : d < zmodWeight a) :
    juntaPolyCoeff f a = 0 := by
  refine AddSubgroup.closure_induction
    (k := {f | IsJunta d f})
    (p := fun g _ ↦ juntaPolyCoeff g a = 0)
    (fun g hg ↦ ?_)
    (by simp [juntaPolyCoeff])
    (fun g₁ g₂ _ _ ih₁ ih₂ ↦ by rw [juntaPolyCoeff_add, ih₁, ih₂, add_zero])
    (fun g _ ih ↦ by rw [juntaPolyCoeff_neg, ih, neg_zero])
    hf
  rcases hg with ⟨J, hJ, hdep⟩
  have hnot_sub : ¬ zmodSupport a ⊆ J := by
    intro hsub
    have hle := (Finset.card_le_card hsub).trans hJ
    unfold zmodWeight at ha
    omega
  obtain ⟨i₀, hi₀_supp, hi₀_not_J⟩ := Finset.not_subset.mp hnot_sub
  exact juntaPolyCoeff_eq_zero_of_dependsOn hdep (by simpa using hi₀_not_J)
    (mem_zmodSupport.mp hi₀_supp)

/-- Every function `f : (ι → ZMod s) → G` of junta-degree at most `d` equals its degree-`≤ d`
junta-polynomial `evalJuntaPoly d (juntaPolyCoeff f)`. -/
theorem evalJuntaPoly_juntaPolyCoeff {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G]
    {d : ℕ} {f : (ι → ZMod s) → G} (hf : HasJuntaDegreeLE d f) :
    evalJuntaPoly d (juntaPolyCoeff f) = f := by
  ext x
  rw [← evalJuntaPoly_card_juntaPolyCoeff f x, evalJuntaPoly_eq_sum, evalJuntaPoly_eq_sum]
  refine Finset.sum_subset (fun a ha ↦ ?_) (fun a _ hnot ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, Finset.card_le_univ (zmodSupport a)⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    rw [juntaPolyCoeff_eq_zero_of_hasJuntaDegreeLE hf hnot, smul_zero]

/-- Coefficient extraction: for any `coeff : (ι → ZMod s) → G`, `d : ℕ`, and `a` with
`zmodWeight a ≤ d`, `juntaPolyCoeff (evalJuntaPoly d coeff) a = coeff a`. -/
theorem juntaPolyCoeff_evalJuntaPoly {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G]
    (d : ℕ) (coeff : (ι → ZMod s) → G) {a : ι → ZMod s} (ha : zmodWeight a ≤ d) :
    juntaPolyCoeff (evalJuntaPoly d coeff) a = coeff a := by
  unfold juntaPolyCoeff
  simp_rw [evalJuntaPoly_eq_sum]
  -- For `T ⊆ zmodSupport a` and `b` with `zmodWeight b ≤ d`,
  -- `juntaMonomial b (restrictToFinset a T)` is `1` iff `b = restrictToFinset a U` (`U ⊆ T`).
  have hterm : ∀ T ∈ (zmodSupport a).powerset,
      (∑ b ∈ Finset.univ.filter (fun b : ι → ZMod s ↦ zmodWeight b ≤ d),
        juntaMonomial b (restrictToFinset a T) • coeff b) =
      ∑ U ∈ T.powerset, coeff (restrictToFinset a U) := by
    intro T hT
    have hTa : T ⊆ zmodSupport a := Finset.mem_powerset.mp hT
    symm
    have hinj : ∀ U₁ ∈ T.powerset, ∀ U₂ ∈ T.powerset,
        restrictToFinset a U₁ = restrictToFinset a U₂ → U₁ = U₂ := by
      intro U₁ hU₁ U₂ hU₂ hEq
      have hUa₁ : U₁ ⊆ zmodSupport a := (Finset.mem_powerset.mp hU₁).trans hTa
      have hUa₂ : U₂ ⊆ zmodSupport a := (Finset.mem_powerset.mp hU₂).trans hTa
      rw [← zmodSupport_restrictToFinset a hUa₁, ← zmodSupport_restrictToFinset a hUa₂, hEq]
    calc ∑ U ∈ T.powerset, coeff (restrictToFinset a U)
      _ = ∑ U ∈ T.powerset,
            juntaMonomial (restrictToFinset a U) (restrictToFinset a T) •
              coeff (restrictToFinset a U) := by
          refine Finset.sum_congr rfl fun U hU ↦ ?_
          have hUT : U ⊆ T := Finset.mem_powerset.mp hU
          have hall : ∀ i, restrictToFinset a U i ≠ 0 →
              restrictToFinset a T i = restrictToFinset a U i := by
            intro i hi
            simp only [restrictToFinset] at hi ⊢
            by_cases hiU : i ∈ U
            · simp [hiU, hUT hiU]
            · simp [hiU] at hi
          rw [juntaMonomial_eq_ite]
          simp only [eq_true hall, ↓reduceIte, one_smul]
      _ = ∑ b ∈ T.powerset.image (restrictToFinset a),
            juntaMonomial b (restrictToFinset a T) • coeff b :=
          (Finset.sum_image
            (f := fun b ↦ juntaMonomial b (restrictToFinset a T) • coeff b) hinj).symm
      _ = ∑ b ∈ Finset.univ.filter (fun b : ι → ZMod s ↦ zmodWeight b ≤ d),
            juntaMonomial b (restrictToFinset a T) • coeff b := by
          refine Finset.sum_subset (Finset.image_subset_iff.mpr fun U hU ↦ ?_) fun b _ hnot ↦ ?_
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hUa : U ⊆ zmodSupport a := (Finset.mem_powerset.mp hU).trans hTa
            unfold zmodWeight
            rw [zmodSupport_restrictToFinset a hUa]
            exact (Finset.card_le_card hUa).trans ha
          · rw [juntaMonomial_eq_ite]
            by_cases hall : ∀ i, b i ≠ 0 → restrictToFinset a T i = b i
            · exfalso
              apply hnot
              refine Finset.mem_image.mpr
                ⟨zmodSupport b, Finset.mem_powerset.mpr fun i hi ↦ ?_, ?_⟩
              · have hbi : b i ≠ 0 := mem_zmodSupport.mp hi
                have hri := hall i hbi
                simp only [restrictToFinset] at hri
                by_cases hiT : i ∈ T
                · exact hiT
                · simp [hiT] at hri
                  exact False.elim (hbi hri.symm)
              · ext i
                simp only [restrictToFinset, mem_zmodSupport]
                by_cases hbi : b i ≠ 0
                · have hri := hall i hbi
                  simp only [restrictToFinset] at hri
                  split_ifs at hri with hiT
                  · simp [hbi, hri]
                  · exact False.elim (hbi hri.symm)
                · push Not at hbi
                  simp [hbi]
            · simp only [eq_false hall, ↓reduceIte, zero_smul]
  calc ∑ T ∈ (zmodSupport a).powerset,
        ((-1 : ℤ) ^ ((zmodSupport a).card - T.card)) •
          ∑ b ∈ Finset.univ.filter (fun b : ι → ZMod s ↦ zmodWeight b ≤ d),
            juntaMonomial b (restrictToFinset a T) • coeff b
    _ = ∑ T ∈ (zmodSupport a).powerset,
          ∑ U ∈ T.powerset,
            ((-1 : ℤ) ^ ((zmodSupport a).card - T.card)) • coeff (restrictToFinset a U) := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [hterm T hT, Finset.smul_sum]
    _ = ∑ p ∈ (zmodSupport a).powerset.sigma (fun T ↦ T.powerset),
          ((-1 : ℤ) ^ ((zmodSupport a).card - p.1.card)) • coeff (restrictToFinset a p.2) :=
        (Finset.sum_sigma (zmodSupport a).powerset (fun T ↦ T.powerset)
          (fun p ↦ ((-1 : ℤ) ^ ((zmodSupport a).card - p.1.card)) •
            coeff (restrictToFinset a p.2))).symm
    _ = ∑ q ∈ (zmodSupport a).powerset.sigma (fun U ↦ ((zmodSupport a) \ U).powerset),
          ((-1 : ℤ) ^ (((zmodSupport a) \ q.1).card - q.2.card)) •
            coeff (restrictToFinset a q.1) := by
        let X := zmodSupport a
        refine Finset.sum_bij
          (fun p _ ↦ ⟨p.2, p.1 \ p.2⟩)
          (fun p hp ↦ ?_)
          (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
          (fun q hq ↦ ?_)
          (fun p hp ↦ ?_)
        · rcases Finset.mem_sigma.mp hp with ⟨hT, hU⟩
          have hTX : p.1 ⊆ X := Finset.mem_powerset.mp hT
          have hUT : p.2 ⊆ p.1 := Finset.mem_powerset.mp hU
          exact Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr (hUT.trans hTX),
            Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hTX Subset.rfl)⟩
        · rcases Finset.mem_sigma.mp hp₁ with ⟨_, hU₁⟩
          rcases Finset.mem_sigma.mp hp₂ with ⟨_, hU₂⟩
          have hUT₁ : p₁.2 ⊆ p₁.1 := Finset.mem_powerset.mp hU₁
          have hUT₂ : p₂.2 ⊆ p₂.1 := Finset.mem_powerset.mp hU₂
          have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst hEq
          have h3 : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
          have h1 : p₁.1 = p₂.1 := by
            rw [← Finset.sdiff_union_of_subset hUT₁, ← Finset.sdiff_union_of_subset hUT₂, h3, h2]
          exact Sigma.ext h1 (heq_of_eq h2)
        · rcases Finset.mem_sigma.mp hq with ⟨hU, hV⟩
          have hUX : q.1 ⊆ X := Finset.mem_powerset.mp hU
          have hVX : q.2 ⊆ X \ q.1 := Finset.mem_powerset.mp hV
          refine ⟨⟨q.1 ∪ q.2, q.1⟩, Finset.mem_sigma.mpr
            ⟨Finset.mem_powerset.mpr (Finset.union_subset hUX (hVX.trans sdiff_subset)),
              Finset.mem_powerset.mpr Finset.subset_union_left⟩, ?_⟩
          refine Sigma.ext rfl (heq_of_eq ?_)
          have hdisj : Disjoint q.1 q.2 :=
            Finset.disjoint_left.mpr fun i hi1 hi2 ↦ (Finset.mem_sdiff.mp (hVX hi2)).2 hi1
          exact Finset.union_sdiff_cancel_left hdisj
        · rcases Finset.mem_sigma.mp hp with ⟨hT, hU⟩
          have hTX : p.1 ⊆ X := Finset.mem_powerset.mp hT
          have hUT : p.2 ⊆ p.1 := Finset.mem_powerset.mp hU
          have hcard : X.card - p.1.card = (X \ p.2).card - (p.1 \ p.2).card := by
            have hc1 : (X \ p.2).card = X.card - p.2.card :=
              Finset.card_sdiff_of_subset (hUT.trans hTX)
            have hc2 : (p.1 \ p.2).card = p.1.card - p.2.card :=
              Finset.card_sdiff_of_subset hUT
            have hle1 : p.1.card ≤ X.card := Finset.card_le_card hTX
            have hle2 : p.2.card ≤ p.1.card := Finset.card_le_card hUT
            omega
          rw [hcard]
    _ = ∑ U ∈ (zmodSupport a).powerset,
          (∑ V ∈ ((zmodSupport a) \ U).powerset,
            (-1 : ℤ) ^ (((zmodSupport a) \ U).card - V.card)) •
            coeff (restrictToFinset a U) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun U _ ↦ by
          dsimp only
          exact Finset.sum_smul.symm
    _ = coeff (restrictToFinset a (zmodSupport a)) := by
        simp_rw [sum_powerset_neg_one_pow_sub]
        rw [Finset.sum_eq_single (zmodSupport a)]
        · simp
        · intro U hU hne
          have hsub : U ⊆ zmodSupport a := Finset.mem_powerset.mp hU
          have hne_empty : (zmodSupport a) \ U ≠ ∅ := by
            intro hemp
            exact hne (Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
          simp [hne_empty]
        · intro hnot
          exact False.elim (hnot (Finset.mem_powerset.mpr Subset.rfl))
    _ = coeff a := by
        congr 1
        ext i
        simp only [restrictToFinset, mem_zmodSupport]
        by_cases ha_i : a i ≠ 0
        · simp [ha_i]
        · push Not at ha_i
          simp [ha_i]

/-- Characterization: `f : (ι → ZMod s) → G` has junta-degree at most `d` if and only if it is
computed by some degree-`≤ d` junta polynomial. -/
theorem hasJuntaDegreeLE_iff_exists_juntaPoly {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [NeZero s] [AddCommGroup G]
    (d : ℕ) (f : (ι → ZMod s) → G) :
    HasJuntaDegreeLE d f ↔ ∃ coeff : (ι → ZMod s) → G, evalJuntaPoly d coeff = f := by
  classical
  exact ⟨fun hf ↦ ⟨juntaPolyCoeff f, evalJuntaPoly_juntaPolyCoeff hf⟩,
    fun ⟨coeff, hcoeff⟩ ↦ hcoeff ▸ hasJuntaDegreeLE_evalJuntaPoly d coeff⟩

/-- Uniqueness of the degree-`≤ d` junta-polynomial representation: two degree-`≤ d` junta
polynomials agree as functions `(ι → ZMod s) → G` iff their coefficients agree on all `a` with
`zmodWeight a ≤ d`. -/
theorem evalJuntaPoly_eq_iff {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [NeZero s] [AddCommGroup G]
    (d : ℕ) (c₁ c₂ : (ι → ZMod s) → G) :
    evalJuntaPoly d c₁ = evalJuntaPoly d c₂ ↔
      ∀ a : ι → ZMod s, zmodWeight a ≤ d → c₁ a = c₂ a := by
  classical
  constructor
  · intro hEq a ha
    rw [← juntaPolyCoeff_evalJuntaPoly d c₁ ha, ← juntaPolyCoeff_evalJuntaPoly d c₂ ha, hEq]
  · intro hEq
    ext x
    rw [evalJuntaPoly_eq_sum, evalJuntaPoly_eq_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [hEq a (Finset.mem_filter.mp ha).2]

/-- **Group-valued Schwartz–Zippel non-roots bound for junta polynomials**: for `s ≥ 1`, any
nonzero degree-`≤ d` junta polynomial `P = evalJuntaPoly d coeff : (ι → ZMod s) → G` (with at least
one nonzero coefficient `coeff a ≠ 0` of weight `zmodWeight a ≤ d`) has at least
`s ^ (Fintype.card ι - d)` non-roots in `ι → ZMod s`. -/
theorem pow_sub_le_card_nonroots_evalJuntaPoly {ι : Type u} {s : ℕ} {G : Type w}
    [Fintype ι] [DecidableEq ι] [NeZero s] [AddCommGroup G] [DecidableEq G]
    (d : ℕ) (coeff : (ι → ZMod s) → G)
    (hne : ∃ a : ι → ZMod s, zmodWeight a ≤ d ∧ coeff a ≠ 0) :
    s ^ (Fintype.card ι - d) ≤
      (Finset.univ.filter fun x : ι → ZMod s ↦ evalJuntaPoly d coeff x ≠ 0).card := by
  -- Induct on finite types `ι` via `Fintype.induction_empty_option`.
  revert d coeff
  refine Fintype.induction_empty_option
    (P := fun (κ : Type u) (_ : Fintype κ) ↦
      ∀ [Fintype (κ → ZMod s)] (d : ℕ) (coeff : (κ → ZMod s) → G),
        (∃ a : κ → ZMod s, zmodWeight a ≤ d ∧ coeff a ≠ 0) →
        s ^ (Fintype.card κ - d) ≤
          (Finset.univ.filter fun x : κ → ZMod s ↦ evalJuntaPoly d coeff x ≠ 0).card)
    (fun α β _ e ih [inst_fin : Fintype _] d coeff ⟨a₀, ha₀_wt, ha₀_ne⟩ ↦ ?_)
    (fun [inst_fin : Fintype _] d coeff ⟨a₀, ha₀_wt, ha₀_ne⟩ ↦ ?_)
    (fun α _ ih [inst_fin : Fintype _] d coeff ⟨a₀, ha₀_wt, ha₀_ne⟩ ↦ ?_)
    ι
  · -- Transport along equivalence `e : α ≃ β`.
    classical
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    obtain rfl : inst_fin = Pi.instFintype := Subsingleton.elim _ _
    let e_pi : (α → ZMod s) ≃ (β → ZMod s) :=
      Equiv.arrowCongr e (Equiv.refl (ZMod s))
    have he_pi_apply : ∀ (a : α → ZMod s) (j : β), e_pi a j = a (e.symm j) :=
      fun _ _ ↦ rfl
    have hwt : ∀ a : α → ZMod s, zmodWeight (e_pi a) = zmodWeight a := by
      intro a
      unfold zmodWeight zmodSupport
      refine Finset.card_bij (fun j _ ↦ e.symm j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hj' := (Finset.mem_filter.mp hj).2
          rwa [he_pi_apply] at hj'⟩)
        (fun j₁ _ j₂ _ h ↦ e.symm.injective h)
        (fun i hi ↦ ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [he_pi_apply, e.symm_apply_apply]
          exact (Finset.mem_filter.mp hi).2⟩, e.symm_apply_apply i⟩)
    have hmon : ∀ a x : α → ZMod s, juntaMonomial (e_pi a) (e_pi x) = juntaMonomial a x := by
      intro a x
      rw [juntaMonomial_eq_ite, juntaMonomial_eq_ite]
      have hiff : (∀ j, e_pi a j ≠ 0 → e_pi x j = e_pi a j) ↔ (∀ i, a i ≠ 0 → x i = a i) := by
        constructor
        · intro h' i hi
          have h1 := h' (e i) (by rw [he_pi_apply, e.symm_apply_apply]; exact hi)
          simpa [he_pi_apply, e.symm_apply_apply] using h1
        · intro h j hj
          have h1 := h (e.symm j) (by rwa [he_pi_apply] at hj)
          rwa [he_pi_apply, he_pi_apply]
      by_cases h : ∀ i, a i ≠ 0 → x i = a i
      · simp only [eq_true h, eq_true (hiff.mpr h), ↓reduceIte]
      · simp only [eq_false h, eq_false (mt hiff.mp h), ↓reduceIte]
    let coeff_α : (α → ZMod s) → G := fun a ↦ coeff (e_pi a)
    have heval : ∀ x : α → ZMod s, evalJuntaPoly d coeff (e_pi x) = evalJuntaPoly d coeff_α x := by
      intro x
      rw [evalJuntaPoly_eq_sum, evalJuntaPoly_eq_sum]
      symm
      refine Finset.sum_bij (fun a _ ↦ e_pi a)
        (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hwt a).trans_le (Finset.mem_filter.mp ha).2⟩)
        (fun a₁ _ a₂ _ h ↦ e_pi.injective h)
        (fun b hb ↦ ⟨e_pi.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hb_wt := (Finset.mem_filter.mp hb).2
          have hwt_b : zmodWeight (e_pi.symm b) = zmodWeight b := by
            rw [← hwt (e_pi.symm b), e_pi.apply_symm_apply]
          omega⟩, e_pi.apply_symm_apply b⟩)
        (fun a _ ↦ by dsimp [coeff_α]; rw [hmon])
    have hcard_eq : (Finset.univ.filter fun y : β → ZMod s ↦ evalJuntaPoly d coeff y ≠ 0).card =
        (Finset.univ.filter fun x : α → ZMod s ↦ evalJuntaPoly d coeff_α x ≠ 0).card := by
      symm
      refine Finset.card_bij (fun x _ ↦ e_pi x)
        (fun x hx ↦ by
          rw [Finset.mem_filter] at hx ⊢
          exact ⟨Finset.mem_univ _, by rw [heval]; exact hx.2⟩)
        (fun x₁ _ x₂ _ h ↦ e_pi.injective h)
        (fun y hy ↦ ⟨e_pi.symm y, ?_, e_pi.apply_symm_apply y⟩)
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← heval, e_pi.apply_symm_apply]
      exact hy.2
    rw [Fintype.card_congr e.symm, hcard_eq]
    refine ih d coeff_α ⟨e_pi.symm a₀, ?_, ?_⟩
    · have := hwt (e_pi.symm a₀)
      rw [e_pi.apply_symm_apply] at this
      omega
    · dsimp [coeff_α]; rwa [e_pi.apply_symm_apply]
  · -- Base case `PEmpty`: `PEmpty → ZMod s` has 1 element, and `evalJuntaPoly d coeff a₀ ≠ 0`.
    classical
    obtain rfl : inst_fin = Pi.instFintype := Subsingleton.elim _ _
    have ha₀_eq : ∀ b : PEmpty → ZMod s, b = a₀ := fun b ↦ Subsingleton.elim b a₀
    have heval : evalJuntaPoly d coeff a₀ = coeff a₀ := by
      rw [evalJuntaPoly_eq_sum]
      rw [Finset.sum_eq_single a₀]
      · have hmon1 : juntaMonomial a₀ a₀ = 1 := by
          rw [juntaMonomial_eq_ite]
          simp
        rw [hmon1, one_smul]
      · intro b _ hb
        exact False.elim (hb (ha₀_eq b))
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀_wt⟩))
    have hpos : 0 < (Finset.univ.filter fun x : PEmpty → ZMod s ↦
        evalJuntaPoly d coeff x ≠ 0).card :=
      Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, heval.symm ▸ ha₀_ne⟩⟩
    have hcard0 : Fintype.card PEmpty = 0 := Fintype.card_pempty
    rw [hcard0, Nat.zero_sub, pow_zero]
    exact hpos
  · -- Inductive step `Option α`: split by coordinate `none : Option α`.
    classical
    obtain rfl : inst_fin = Pi.instFintype := Subsingleton.elim _ _
    let extOpt (b : ZMod s) (a' : α → ZMod s) : Option α → ZMod s
      | none => b
      | some i => a' i
    let sliceCoeff (b : ZMod s) (a' : α → ZMod s) : G := coeff (extOpt b a')
    have hwt_ext : ∀ (b : ZMod s) (a' : α → ZMod s),
        zmodWeight (extOpt b a') = zmodWeight a' + (if b = 0 then 0 else 1) := by
      intro b a'
      unfold zmodWeight zmodSupport
      have hbij : (Finset.univ.filter fun o : Option α ↦ extOpt b a' o ≠ 0) =
          (Finset.univ.filter fun i : α ↦ a' i ≠ 0).map ⟨Option.some, Option.some_injective α⟩ ∪
          (if b = 0 then ∅ else {none}) := by
        ext o
        cases o with
        | none =>
            by_cases hb : b = 0 <;> simp [extOpt, hb]
        | some i =>
            by_cases hb : b = 0 <;> simp [extOpt, hb]
      rw [hbij, Finset.card_union_of_disjoint]
      · rw [Finset.card_map]
        by_cases hb : b = 0 <;> simp [hb]
      · rw [Finset.disjoint_left]
        intro o ho hmem
        rcases Finset.mem_map.mp ho with ⟨i, _, rfl⟩
        by_cases hb : b = 0 <;> simp [hb] at hmem
    -- Decompose `evalJuntaPoly d coeff (extOpt y₀ x')`.
    have hdecomp : ∀ (y₀ : ZMod s) (x' : α → ZMod s),
        evalJuntaPoly d coeff (extOpt y₀ x') =
          evalJuntaPoly d (sliceCoeff 0) x' +
            if hd : 1 ≤ d then
              ∑ b ∈ Finset.univ.filter (fun b : ZMod s ↦ b ≠ 0),
                kroneckerZMod b y₀ • evalJuntaPoly (d - 1) (sliceCoeff b) x'
            else 0 := by
      intro y₀ x'
      -- Split `a : Option α → ZMod s` according to `a none = 0` vs `a none ≠ 0`.
      rw [evalJuntaPoly_eq_sum, evalJuntaPoly_eq_sum]
      simp_rw [evalJuntaPoly_eq_sum]
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun a : Option α → ZMod s ↦ zmodWeight a ≤ d)
        (fun a ↦ a none = 0)]
      congr 1
      · -- `a none = 0` part equals `evalJuntaPoly d (sliceCoeff 0) x'`.
        symm
        refine Finset.sum_bij (fun a' _ ↦ extOpt 0 a')
          (fun a' ha' ↦ ?_)
          (fun a₁ _ a₂ _ h ↦ ?_)
          (fun a ha ↦ ?_)
          (fun a' _ ↦ ?_)
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [hwt_ext]; simpa using (Finset.mem_filter.mp ha').2
        · ext i; exact congrFun h (some i)
        · rcases Finset.mem_filter.mp ha with ⟨ha_wt, ha0⟩
          refine ⟨fun i ↦ a (some i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have heq_a : extOpt 0 (fun i ↦ a (some i)) = a := by
              ext o; cases o <;> simp [extOpt, ha0]
            have hw := (Finset.mem_filter.mp ha_wt).2
            rw [← heq_a, hwt_ext] at hw
            simpa using hw
          · ext o; cases o <;> simp [extOpt, ha0]
        · have hmon : juntaMonomial (extOpt 0 a') (extOpt y₀ x') = juntaMonomial a' x' := by
            rw [juntaMonomial_eq_ite, juntaMonomial_eq_ite]
            have hiff : (∀ o : Option α, extOpt 0 a' o ≠ 0 → extOpt y₀ x' o = extOpt 0 a' o) ↔
                (∀ i : α, a' i ≠ 0 → x' i = a' i) := by
              constructor
              · intro h i hi; exact h (some i) hi
              · intro h o ho; cases o with
                | none => simp [extOpt] at ho
                | some i => exact h i ho
            by_cases hc : ∀ i, a' i ≠ 0 → x' i = a' i
            · simp only [eq_true hc, eq_true (hiff.mpr hc), ↓reduceIte]
            · simp only [eq_false hc, eq_false (mt hiff.mp hc), ↓reduceIte]
          rw [hmon]
      · -- `a none ≠ 0` part.
        by_cases hd : 1 ≤ d
        · simp only [hd, ↓reduceDIte]
          symm
          have hsum_sigma :
              (∑ b ∈ Finset.univ.filter (fun b : ZMod s ↦ b ≠ 0),
                kroneckerZMod b y₀ •
                  ∑ a' ∈ Finset.univ.filter (fun a' : α → ZMod s ↦ zmodWeight a' ≤ d - 1),
                    juntaMonomial a' x' • sliceCoeff b a') =
              ∑ p ∈ (Finset.univ.filter (fun b : ZMod s ↦ b ≠ 0)).sigma
                (fun _ ↦ Finset.univ.filter (fun a' : α → ZMod s ↦ zmodWeight a' ≤ d - 1)),
                (kroneckerZMod p.1 y₀ * juntaMonomial p.2 x') • sliceCoeff p.1 p.2 := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [mul_smul]
          rw [hsum_sigma]
          refine Finset.sum_bij (fun p _ ↦ extOpt p.1 p.2)
            (fun p hp ↦ ?_)
            (fun p₁ _ p₂ _ h ↦ ?_)
            (fun a ha ↦ ?_)
            (fun p hp ↦ ?_)
          · rcases Finset.mem_sigma.mp hp with ⟨hb, ha'⟩
            have hb_ne : p.1 ≠ 0 := (Finset.mem_filter.mp hb).2
            have ha'_wt : zmodWeight p.2 ≤ d - 1 := (Finset.mem_filter.mp ha').2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hb_ne⟩
            rw [hwt_ext]; simp only [hb_ne, ↓reduceIte]
            omega
          · have h1 : p₁.1 = p₂.1 := congrFun h none
            have h2 : p₁.2 = p₂.2 := by ext i; exact congrFun h (some i)
            exact Sigma.ext h1 (heq_of_eq h2)
          · rcases Finset.mem_filter.mp ha with ⟨ha_wt, ha_ne⟩
            have hw : zmodWeight a ≤ d := (Finset.mem_filter.mp ha_wt).2
            have heq_a : extOpt (a none) (fun i ↦ a (some i)) = a := by
              ext o; cases o <;> rfl
            refine ⟨⟨a none, fun i ↦ a (some i)⟩, Finset.mem_sigma.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, heq_a⟩
            rw [← heq_a, hwt_ext] at hw
            simp only [ha_ne, ↓reduceIte] at hw
            dsimp only
            omega
          · rcases Finset.mem_sigma.mp hp with ⟨hb, _⟩
            have hb_ne : p.1 ≠ 0 := (Finset.mem_filter.mp hb).2
            have hmon : juntaMonomial (extOpt p.1 p.2) (extOpt y₀ x') =
                kroneckerZMod p.1 y₀ * juntaMonomial p.2 x' := by
              rw [juntaMonomial_eq_ite, juntaMonomial_eq_ite]
              by_cases hy : y₀ = p.1
              · subst hy
                rw [kroneckerZMod_self, one_mul]
                have hiff : (∀ o, extOpt p.1 p.2 o ≠ 0 → extOpt p.1 x' o = extOpt p.1 p.2 o) ↔
                    (∀ i, p.2 i ≠ 0 → x' i = p.2 i) := by
                  constructor
                  · intro h i hi; exact h (some i) hi
                  · intro h o ho; cases o with
                    | none => rfl
                    | some i => exact h i ho
                by_cases hc : ∀ i, p.2 i ≠ 0 → x' i = p.2 i
                · simp only [eq_true hc, eq_true (hiff.mpr hc), ↓reduceIte]
                · simp only [eq_false hc, eq_false (mt hiff.mp hc), ↓reduceIte]
              · rw [kroneckerZMod_eq_zero_of_ne hy, zero_mul]
                have hnot : ¬ ∀ o, extOpt p.1 p.2 o ≠ 0 → extOpt y₀ x' o = extOpt p.1 p.2 o :=
                  fun h ↦ hy (h none hb_ne)
                simp only [eq_false hnot, ↓reduceIte]
            rw [hmon]
        · simp only [hd, ↓reduceDIte]
          have hd0 : d = 0 := by omega
          subst hd0
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          rcases Finset.mem_filter.mp ha with ⟨ha_wt, ha_ne⟩
          have hw := (Finset.mem_filter.mp ha_wt).2
          have hmem : none ∈ zmodSupport a := mem_zmodSupport.mpr ha_ne
          have hpos : 1 ≤ zmodWeight a := Finset.card_pos.mpr ⟨none, hmem⟩
          omega
    -- Case split on whether some `b ≠ 0` has a nonzero coefficient in `sliceCoeff b` of
    -- weight `≤ d - 1`.
    by_cases hex_b : ∃ (b : ZMod s) (a' : α → ZMod s),
        b ≠ 0 ∧ 1 ≤ d ∧ zmodWeight a' ≤ d - 1 ∧ sliceCoeff b a' ≠ 0
    · obtain ⟨b_star, a'_star, hb_star, hd1, ha'_wt, ha'_ne⟩ := hex_b
      have hcard_opt : Fintype.card (Option α) - d = Fintype.card α - (d - 1) := by
        rw [Fintype.card_option]
        omega
      rw [hcard_opt]
      have hih := ih (d - 1) (sliceCoeff b_star) ⟨a'_star, ha'_wt, ha'_ne⟩
      refine hih.trans ?_
      -- Map each non-root `x'` of `evalJuntaPoly (d - 1) (sliceCoeff b_star)` injectively to a
      -- non-root of `evalJuntaPoly d coeff`: pick `y₀ = 0` if `P₀(x') ≠ 0`, else `y₀ = b_star`.
      refine Finset.card_le_card_of_injOn
        (fun x' ↦ extOpt (if evalJuntaPoly d (sliceCoeff 0) x' ≠ 0 then 0 else b_star) x')
        (fun x' hx' ↦ ?_)
        (fun x₁ _ x₂ _ hEq ↦ by ext i; exact congrFun hEq (some i))
      have hx'_ne : evalJuntaPoly (d - 1) (sliceCoeff b_star) x' ≠ 0 :=
        (Finset.mem_filter.mp hx').2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      by_cases hP0 : evalJuntaPoly d (sliceCoeff 0) x' ≠ 0
      · have hite0 : (if evalJuntaPoly d (sliceCoeff 0) x' ≠ 0 then 0 else b_star) = 0 := by
          simp [hP0]
        rw [hite0, hdecomp]
        simp only [hd1, ↓reduceDIte]
        have hsum0 : (∑ b ∈ Finset.univ.filter (fun b : ZMod s ↦ b ≠ 0),
            kroneckerZMod b 0 • evalJuntaPoly (d - 1) (sliceCoeff b) x') = 0 := by
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hb_ne : b ≠ 0 := (Finset.mem_filter.mp hb).2
          rw [kroneckerZMod_eq_zero_of_ne hb_ne.symm, zero_smul]
        rw [hsum0, add_zero]
        exact hP0
      · push Not at hP0
        simp only [hP0, ne_eq, not_true_eq_false, ↓reduceIte, hdecomp, hd1, ↓reduceDIte, zero_add]
        rw [Finset.sum_eq_single b_star]
        · simpa [kroneckerZMod_self] using hx'_ne
        · intro b hb hne_b
          rw [kroneckerZMod_eq_zero_of_ne hne_b.symm, zero_smul]
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_star⟩))
    · -- Every `b ≠ 0` slice vanishes! Then `a₀ none = 0`, so `sliceCoeff 0` has a nonzero coeff.
      have ha₀_none : a₀ none = 0 := by
        by_contra hne0
        have heq_a₀ : extOpt (a₀ none) (fun i ↦ a₀ (some i)) = a₀ := by
          ext o; cases o <;> rfl
        have hw := ha₀_wt
        rw [← heq_a₀, hwt_ext] at hw
        simp only [hne0, ↓reduceIte] at hw
        exact hex_b ⟨a₀ none, fun i ↦ a₀ (some i), hne0, by omega, by omega, by
          dsimp [sliceCoeff]; rwa [heq_a₀]⟩
      have heq_a₀ : extOpt 0 (fun i ↦ a₀ (some i)) = a₀ := by
        ext o; cases o <;> simp [extOpt, ha₀_none]
      have ha₀'_wt : zmodWeight (fun i ↦ a₀ (some i)) ≤ d := by
        have hw := ha₀_wt
        rw [← heq_a₀, hwt_ext] at hw
        simpa using hw
      have hih := ih d (sliceCoeff 0) ⟨fun i ↦ a₀ (some i), ha₀'_wt, by
        dsimp [sliceCoeff]; rwa [heq_a₀]⟩
      -- For every `y₀ : ZMod s` and `x'`, `evalJuntaPoly d coeff (extOpt y₀ x') = P₀(x')`.
      have heval_const : ∀ (y₀ : ZMod s) (x' : α → ZMod s),
          evalJuntaPoly d coeff (extOpt y₀ x') = evalJuntaPoly d (sliceCoeff 0) x' := by
        intro y₀ x'
        rw [hdecomp]
        split_ifs with hd1
        · convert add_zero _
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          have hb_ne : b ≠ 0 := (Finset.mem_filter.mp hb).2
          have hP_zero : evalJuntaPoly (d - 1) (sliceCoeff b) x' = 0 := by
            rw [evalJuntaPoly_eq_sum]
            refine Finset.sum_eq_zero fun a' ha' ↦ ?_
            have hcoeff0 : sliceCoeff b a' = 0 := by
              by_contra hne_c
              exact hex_b ⟨b, a', hb_ne, hd1, (Finset.mem_filter.mp ha').2, hne_c⟩
            rw [hcoeff0, smul_zero]
          rw [hP_zero, smul_zero]
        · exact add_zero _
      -- Thus `#nonroots ≥ s * #nonroots(P₀) ≥ s * s ^ (|α| - d) ≥ s ^ (|Option α| - d)`.
      let S₀ := Finset.univ.filter fun x' : α → ZMod s ↦ evalJuntaPoly d (sliceCoeff 0) x' ≠ 0
      have hprod_le : s * S₀.card ≤
          (Finset.univ.filter fun x : Option α → ZMod s ↦ evalJuntaPoly d coeff x ≠ 0).card := by
        have hs_card : s * S₀.card = ((Finset.univ : Finset (ZMod s)) ×ˢ S₀).card := by
          rw [Finset.card_product, Finset.card_univ, ZMod.card]
        rw [hs_card]
        refine Finset.card_le_card_of_injOn (fun p ↦ extOpt p.1 p.2)
          (fun p hp ↦ ?_)
          (fun p₁ _ p₂ _ hEq ↦ Prod.ext (congrFun hEq none)
            (by ext i; exact congrFun hEq (some i)))
        have hp2 : evalJuntaPoly d (sliceCoeff 0) p.2 ≠ 0 :=
          (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rwa [heval_const]
      have hpow_le : s ^ (Fintype.card (Option α) - d) ≤ s * s ^ (Fintype.card α - d) := by
        rw [Fintype.card_option]
        by_cases hd_le : d ≤ Fintype.card α
        · have hsub : Fintype.card α + 1 - d = (Fintype.card α - d) + 1 := by omega
          rw [hsub, pow_succ']
        · have hsub0 : Fintype.card α + 1 - d = 0 := by omega
          have hsub0' : Fintype.card α - d = 0 := by omega
          rw [hsub0, hsub0', pow_zero, mul_one]
          exact NeZero.one_le
      exact hpow_le.trans ((Nat.mul_le_mul_left s hih).trans hprod_le)

end JuntaPolynomial

-- Non-vacuity witness: a non-constant degree-1 junta polynomial `(Fin 3 → ZMod 3) → ℤ` has at
-- least `3 ^ (3 - 1) = 9` non-roots.
example :
    let a₀ : Fin 3 → ZMod 3 := fun i ↦ if i = 0 then 1 else 0
    3 ^ (Fintype.card (Fin 3) - 1) ≤
      (Finset.univ.filter fun x : Fin 3 → ZMod 3 ↦
        evalJuntaPoly 1 (fun a ↦ if a = a₀ then (1 : ℤ) else 0) x ≠ 0).card := by
  refine pow_sub_le_card_nonroots_evalJuntaPoly 1 _
    ⟨fun i ↦ if i = 0 then 1 else 0, by decide, by simp⟩

end PaperLib.Coding
