module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# General Metacyclic and Three-Generator Semidirect Presentations

This module develops general finite group presentations in `PresentedGroup` together with cyclic
semidirect-product models over `ZMod`, and specializes them to the six presented group families
arising in the classification of Menon difference sets of order $4p^2$.

## General textbook layer (`PaperLib.GroupTheory`)

- `PaperLib.GroupTheory.hom_ext_fin`: homomorphism extensionality for `Fin n`-generated
  `PresentedGroup`s.
- `PaperLib.GroupTheory.metacyclicRels`, `PaperLib.GroupTheory.MetacyclicPres`: the
  two-generator metacyclic presentation
  $\langle x, z \mid x^m, z^n, z^{-1} x z = x^f \rangle$, with canonical generators `x`, `z`,
  defining relations, and universal lift `MetacyclicPres.lift`.
- `PaperLib.GroupTheory.abelianTwoGenSemidirectRels`,
  `PaperLib.GroupTheory.AbelianTwoGenSemidirectPres`: the three-generator abelian-by-cyclic
  presentation
  $\langle x, y, z \mid x^{m_1}, y^{m_2}, (x, y), z^n, z^{-1} x z = w_1, z^{-1} y z = w_2 \rangle$
  parameterized by words $w_1, w_2 \in F_2$ in the commuting generators $x, y$, with canonical
  generators `x`, `y`, `z`, defining relations, and universal lift
  `AbelianTwoGenSemidirectPres.lift`.
- `PaperLib.GroupTheory.zmodPowHom`, `PaperLib.GroupTheory.zmodProdPowHom`,
  `PaperLib.GroupTheory.monoidHom_ext_zmod`, `PaperLib.GroupTheory.monoidHom_ext_zmodProd`,
  `PaperLib.GroupTheory.semidirect_lift_compat_zmod`,
  `PaperLib.GroupTheory.addEquiv_symm_pow_eq_one`, `PaperLib.GroupTheory.zmodAction`,
  `PaperLib.GroupTheory.zmodFourAction`, `PaperLib.GroupTheory.zmod_sq_eq_neg_one`,
  `PaperLib.GroupTheory.metacyclicAut`, `PaperLib.GroupTheory.SemidirectMetacyclic`,
  `PaperLib.GroupTheory.metacyclicMulEquivOfAut`, `PaperLib.GroupTheory.metacyclicMulEquiv`:
  modular power homomorphisms, general $\mathbb{Z}/n\mathbb{Z}$ semidirect-product actions, and
  the explicit isomorphism `MetacyclicPres m n f ≃* SemidirectMetacyclic m n f hn hf` whenever
  $m > 1$, $n > 1$, and $(f : \mathbb{Z}/m\mathbb{Z})^n = 1$.

## Menon difference set specializations (`PaperLib.Combinatorics.MenonDifferenceSet`)

The six families `IiamsG4`, `IiamsG11`, `IiamsG13`, `IiamsG14`, `IiamsG15`, and `IiamsG16` are
thin abbreviations of `MetacyclicPres` and `AbelianTwoGenSemidirectPres` with $n = 4$ and
exponents $p^2$ (for $G_4$) or $p$ (for $G_{11}, G_{13}, G_{14}, G_{15}, G_{16}$). For $p > 0$,
$G_{11}(p)$ and $G_{13}(p)$ have order $4p^2$, while $G_4(p, f)$ (resp. $G_{14}, G_{15}, G_{16}$)
has order $4p^2$ whenever $f^4 \equiv 1 \pmod{p^2}$ (resp. $\pmod p$), and otherwise can collapse
to a smaller group (when $p = 0$, these presentations are infinite). In the Menon difference set
classification, one specializes to $p$ prime and $(f^2 + 1) \bmod p^2 = 0$ (resp. $\bmod p = 0$),
selecting the $z^2$-inverting regime.

## References

- J. E. Iiams, *On difference sets in groups of order $4p^2$*, J. Combin. Theory Ser. A **72**
  (1995), 256–276.

All results in this module are proved under standard Lean axioms.
* Stephen P. Humphries, Nathan L. Nicholson, *Difference sets disjoint from a subgroup II:
  groups of order $4p^2$*, arXiv:2103.09892 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.GroupTheory

section PresentationHelpers

private lemma of_pow_eq_one {α : Type*} {rels : Set (FreeGroup α)} {i : α} {n : ℕ}
    (h : (FreeGroup.of i) ^ n ∈ rels) : (PresentedGroup.of (rels := rels) i) ^ n = 1 := by
  simpa only [PresentedGroup.of, map_pow] using PresentedGroup.one_of_mem h

private lemma of_mul_comm_of_commutator_mem {α : Type*} {rels : Set (FreeGroup α)} {i j : α}
    (h : (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹ * FreeGroup.of i * FreeGroup.of j ∈ rels) :
    PresentedGroup.of (rels := rels) i * PresentedGroup.of j =
      PresentedGroup.of j * PresentedGroup.of i := by
  have h1 := PresentedGroup.one_of_mem h
  simp only [map_mul, map_inv] at h1
  change (PresentedGroup.of (rels := rels) i)⁻¹ * (PresentedGroup.of (rels := rels) j)⁻¹ *
      PresentedGroup.of i * PresentedGroup.of j = 1 at h1
  have h2 : (PresentedGroup.of (rels := rels) j)⁻¹ * PresentedGroup.of i *
      PresentedGroup.of j = PresentedGroup.of i := by
    have h1' : (PresentedGroup.of (rels := rels) i)⁻¹ *
        ((PresentedGroup.of (rels := rels) j)⁻¹ * PresentedGroup.of i *
          PresentedGroup.of (rels := rels) j) = 1 := by simpa only [mul_assoc] using h1
    exact (inv_mul_eq_one.mp h1').symm
  calc PresentedGroup.of (rels := rels) i * PresentedGroup.of j
    _ = PresentedGroup.of j * ((PresentedGroup.of j)⁻¹ * PresentedGroup.of i *
          PresentedGroup.of j) := by group
    _ = PresentedGroup.of j * PresentedGroup.of i := by rw [h2]

private lemma conj_eq_pow_of_mul_pow_inv_mem {α : Type*} {rels : Set (FreeGroup α)}
    {k i j : α} {f : ℕ}
    (h : (FreeGroup.of k)⁻¹ * FreeGroup.of i * FreeGroup.of k * ((FreeGroup.of j) ^ f)⁻¹ ∈ rels) :
    (PresentedGroup.of (rels := rels) k)⁻¹ * PresentedGroup.of i * PresentedGroup.of k =
      (PresentedGroup.of j) ^ f := by
  have h1 := PresentedGroup.one_of_mem h
  simp only [map_mul, map_inv, map_pow] at h1
  exact mul_inv_eq_one.mp h1

private lemma conj_eq_mk_of_mul_inv_mem {α : Type*} {rels : Set (FreeGroup α)} {k i : α}
    {w : FreeGroup α} (h : (FreeGroup.of k)⁻¹ * FreeGroup.of i * FreeGroup.of k * w⁻¹ ∈ rels) :
    (PresentedGroup.of (rels := rels) k)⁻¹ * PresentedGroup.of i * PresentedGroup.of k =
      PresentedGroup.mk rels w := by
  have h1 := PresentedGroup.one_of_mem h
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

private lemma presented_mk_map_castSucc {rels : Set (FreeGroup (Fin 3))}
    (w : FreeGroup (Fin 2)) :
    PresentedGroup.mk rels (FreeGroup.map Fin.castSucc w) =
      FreeGroup.lift ![PresentedGroup.of (rels := rels) 0,
        PresentedGroup.of (rels := rels) 1] w := by
  have hcomp : (PresentedGroup.mk rels).comp (FreeGroup.map Fin.castSucc) =
      FreeGroup.lift ![PresentedGroup.of (rels := rels) 0,
        PresentedGroup.of (rels := rels) 1] := by
    refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    fin_cases i <;> rfl
  exact DFunLike.congr_fun hcomp w

private lemma lift_vecThree_map_castSucc {G : Type*} [Group G] (gx gy gz : G)
    (w : FreeGroup (Fin 2)) :
    FreeGroup.lift ![gx, gy, gz] (FreeGroup.map Fin.castSucc w) =
      FreeGroup.lift ![gx, gy] w := by
  have hcomp : (FreeGroup.lift ![gx, gy, gz]).comp (FreeGroup.map Fin.castSucc) =
      FreeGroup.lift ![gx, gy] := by
    refine FreeGroup.ext_hom _ _ fun i ↦ ?_
    fin_cases i <;> rfl
  exact DFunLike.congr_fun hcomp w

/-- Homomorphism equality out of a `Fin n`-generated `PresentedGroup` by checking every
generator index `i : Fin n`. -/
theorem hom_ext_fin {n : ℕ} {G : Type*} [Group G] {rels : Set (FreeGroup (Fin n))}
    {φ₁ φ₂ : PresentedGroup rels →* G}
    (h : ∀ i : Fin n, φ₁ (PresentedGroup.of i) = φ₂ (PresentedGroup.of i)) : φ₁ = φ₂ :=
  PresentedGroup.ext h

end PresentationHelpers

/-! ### General two-generator metacyclic presentation -/

section MetacyclicPresentation

/-- Relator set in `FreeGroup (Fin 2)` presenting the two-generator metacyclic group
$\langle x, z \mid x^m, z^n, z^{-1} x z = x^f \rangle$. -/
@[expose] def metacyclicRels (m n f : ℕ) : Set (FreeGroup (Fin 2)) :=
  {(FreeGroup.of 0) ^ m, (FreeGroup.of 1) ^ n,
    (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * ((FreeGroup.of 0) ^ f)⁻¹}

@[simp, grind =] theorem mem_metacyclicRels_iff (m n f : ℕ) (r : FreeGroup (Fin 2)) :
    r ∈ metacyclicRels m n f ↔
      r = (FreeGroup.of 0) ^ m ∨ r = (FreeGroup.of 1) ^ n ∨
        r = (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * ((FreeGroup.of 0) ^ f)⁻¹ := by
  simp [metacyclicRels]

/-- Two-generator metacyclic presentation
$\langle x, z \mid x^m, z^n, z^{-1} x z = x^f \rangle$.
This presentation defines a finite group of order $m n$ only under suitable arithmetic hypotheses
(such as $m, n > 0$ and $f^n \equiv 1 \pmod m$). -/
abbrev MetacyclicPres (m n f : ℕ) : Type := PresentedGroup (metacyclicRels m n f)

namespace MetacyclicPres

/-- First canonical generator `x` of `MetacyclicPres m n f`. -/
@[expose] def x (m n f : ℕ) : MetacyclicPres m n f :=
  PresentedGroup.of (rels := metacyclicRels m n f) 0

/-- Second canonical generator `z` of `MetacyclicPres m n f`. -/
@[expose] def z (m n f : ℕ) : MetacyclicPres m n f :=
  PresentedGroup.of (rels := metacyclicRels m n f) 1

@[simp, grind =] theorem x_pow (m n f : ℕ) : (x m n f) ^ m = 1 :=
  of_pow_eq_one (by simp [metacyclicRels])

@[simp, grind =] theorem z_pow (m n f : ℕ) : (z m n f) ^ n = 1 :=
  of_pow_eq_one (by simp [metacyclicRels])

@[simp, grind =] theorem z_inv_mul_x_mul_z (m n f : ℕ) :
    (z m n f)⁻¹ * x m n f * z m n f = (x m n f) ^ f :=
  conj_eq_pow_of_mul_pow_inv_mem (by simp [metacyclicRels])

@[ext] theorem hom_ext {G : Type*} [Group G] {m n f : ℕ}
    {φ₁ φ₂ : MetacyclicPres m n f →* G}
    (hx : φ₁ (x m n f) = φ₂ (x m n f)) (hz : φ₁ (z m n f) = φ₂ (z m n f)) : φ₁ = φ₂ :=
  hom_ext_fin fun i ↦ by fin_cases i <;> assumption

/-- Universal homomorphism out of `MetacyclicPres m n f` induced by elements `gx, gz : G`
satisfying the defining relations. -/
def lift {G : Type*} [Group G] {m n f : ℕ} (gx gz : G)
    (hx : gx ^ m = 1) (hz : gz ^ n = 1) (hconj : gz⁻¹ * gx * gz = gx ^ f) :
    MetacyclicPres m n f →* G :=
  PresentedGroup.toGroup (f := ![gx, gz]) (by
    intro r hr
    rcases (mem_metacyclicRels_iff m n f r).mp hr with rfl | rfl | rfl
    · simp [hx]
    · simp [hz]
    · simp [hconj])

@[simp, grind =] theorem lift_x {G : Type*} [Group G] {m n f : ℕ} (gx gz : G)
    (hx : gx ^ m = 1) (hz : gz ^ n = 1) (hconj : gz⁻¹ * gx * gz = gx ^ f) :
    lift gx gz hx hz hconj (x m n f) = gx :=
  PresentedGroup.toGroup.of _

@[simp, grind =] theorem lift_z {G : Type*} [Group G] {m n f : ℕ} (gx gz : G)
    (hx : gx ^ m = 1) (hz : gz ^ n = 1) (hconj : gz⁻¹ * gx * gz = gx ^ f) :
    lift gx gz hx hz hconj (z m n f) = gz :=
  PresentedGroup.toGroup.of _

end MetacyclicPres

end MetacyclicPresentation

/-! ### General three-generator abelian-by-cyclic presentation -/

section AbelianTwoGenSemidirectPresentation

/-- Relator set in `FreeGroup (Fin 3)` presenting the three-generator abelian-by-cyclic group
$\langle x, y, z \mid x^{m_1}, y^{m_2}, (x, y), z^n, z^{-1} x z = w_1(x, y),
z^{-1} y z = w_2(x, y) \rangle$, where $w_1, w_2 \in F_2$ are words in the first two
generators. -/
@[expose] def abelianTwoGenSemidirectRels (m₁ m₂ n : ℕ)
    (w₁ w₂ : FreeGroup (Fin 2)) : Set (FreeGroup (Fin 3)) :=
  {(FreeGroup.of 0) ^ m₁, (FreeGroup.of 1) ^ m₂,
    (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1,
    (FreeGroup.of 2) ^ n,
    (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.map Fin.castSucc w₁)⁻¹,
    (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2 * (FreeGroup.map Fin.castSucc w₂)⁻¹}

@[simp, grind =] theorem mem_abelianTwoGenSemidirectRels_iff (m₁ m₂ n : ℕ)
    (w₁ w₂ : FreeGroup (Fin 2)) (r : FreeGroup (Fin 3)) :
    r ∈ abelianTwoGenSemidirectRels m₁ m₂ n w₁ w₂ ↔
      r = (FreeGroup.of 0) ^ m₁ ∨ r = (FreeGroup.of 1) ^ m₂ ∨
        r = (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 ∨
        r = (FreeGroup.of 2) ^ n ∨
        r = (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 * FreeGroup.of 2 *
          (FreeGroup.map Fin.castSucc w₁)⁻¹ ∨
        r = (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2 *
          (FreeGroup.map Fin.castSucc w₂)⁻¹ := by
  simp [abelianTwoGenSemidirectRels]

/-- Three-generator abelian-by-cyclic presentation
$\langle x, y, z \mid x^{m_1}, y^{m_2}, (x, y), z^n, z^{-1} x z = w_1(x, y),
z^{-1} y z = w_2(x, y) \rangle$.
This presentation has order $m_1 m_2 n$ only when $m_1, m_2, n > 0$ and $w_1, w_2$ induce a
well-defined automorphism of $(\mathbb{Z}/m_1\mathbb{Z}) \times (\mathbb{Z}/m_2\mathbb{Z})$ whose
$n$-th iterate is the identity. -/
abbrev AbelianTwoGenSemidirectPres (m₁ m₂ n : ℕ)
    (w₁ w₂ : FreeGroup (Fin 2)) : Type :=
  PresentedGroup (abelianTwoGenSemidirectRels m₁ m₂ n w₁ w₂)

namespace AbelianTwoGenSemidirectPres

/-- First canonical generator `x` of `AbelianTwoGenSemidirectPres m₁ m₂ n w₁ w₂`. -/
@[expose] def x (m₁ m₂ n : ℕ) (w₁ w₂ : FreeGroup (Fin 2)) :
    AbelianTwoGenSemidirectPres m₁ m₂ n w₁ w₂ :=
  PresentedGroup.of (rels := abelianTwoGenSemidirectRels m₁ m₂ n w₁ w₂) 0

/-- Second canonical generator `y` of `AbelianTwoGenSemidirectPres m₁ m₂ n w₁ w₂`. -/
@[expose] def y (m₁ m₂ n : ℕ) (w₁ w₂ : FreeGroup (Fin 2)) :
    AbelianTwoGenSemidirectPres m₁ m₂ n w₁ w₂ :=
  PresentedGroup.of (rels := abelianTwoGenSemidirectRels m₁ m₂ n w₁ w₂) 1

/-- Third canonical generator `z` of `AbelianTwoGenSemidirectPres m₁ m₂ n w₁ w₂`. -/
@[expose] def z (m₁ m₂ n : ℕ) (w₁ w₂ : FreeGroup (Fin 2)) :
    AbelianTwoGenSemidirectPres m₁ m₂ n w₁ w₂ :=
  PresentedGroup.of (rels := abelianTwoGenSemidirectRels m₁ m₂ n w₁ w₂) 2

@[simp, grind =] theorem x_pow (m₁ m₂ n : ℕ) (w₁ w₂ : FreeGroup (Fin 2)) :
    (x m₁ m₂ n w₁ w₂) ^ m₁ = 1 :=
  of_pow_eq_one (by simp [abelianTwoGenSemidirectRels])

@[simp, grind =] theorem y_pow (m₁ m₂ n : ℕ) (w₁ w₂ : FreeGroup (Fin 2)) :
    (y m₁ m₂ n w₁ w₂) ^ m₂ = 1 :=
  of_pow_eq_one (by simp [abelianTwoGenSemidirectRels])

@[simp, grind =] theorem mul_comm_x_y (m₁ m₂ n : ℕ) (w₁ w₂ : FreeGroup (Fin 2)) :
    x m₁ m₂ n w₁ w₂ * y m₁ m₂ n w₁ w₂ = y m₁ m₂ n w₁ w₂ * x m₁ m₂ n w₁ w₂ :=
  of_mul_comm_of_commutator_mem (by simp [abelianTwoGenSemidirectRels])

/-- Generators `x` and `y` commute in `AbelianTwoGenSemidirectPres m₁ m₂ n w₁ w₂`. -/
theorem commute_x_y (m₁ m₂ n : ℕ) (w₁ w₂ : FreeGroup (Fin 2)) :
    Commute (x m₁ m₂ n w₁ w₂) (y m₁ m₂ n w₁ w₂) :=
  mul_comm_x_y m₁ m₂ n w₁ w₂

@[simp, grind =] theorem z_pow (m₁ m₂ n : ℕ) (w₁ w₂ : FreeGroup (Fin 2)) :
    (z m₁ m₂ n w₁ w₂) ^ n = 1 :=
  of_pow_eq_one (by simp [abelianTwoGenSemidirectRels])

@[simp, grind =] theorem z_inv_mul_x_mul_z (m₁ m₂ n : ℕ) (w₁ w₂ : FreeGroup (Fin 2)) :
    (z m₁ m₂ n w₁ w₂)⁻¹ * x m₁ m₂ n w₁ w₂ * z m₁ m₂ n w₁ w₂ =
      FreeGroup.lift ![x m₁ m₂ n w₁ w₂, y m₁ m₂ n w₁ w₂] w₁ := by
  dsimp only [x, y, z]
  rw [← presented_mk_map_castSucc]
  exact conj_eq_mk_of_mul_inv_mem (by simp [abelianTwoGenSemidirectRels])

@[simp, grind =] theorem z_inv_mul_y_mul_z (m₁ m₂ n : ℕ) (w₁ w₂ : FreeGroup (Fin 2)) :
    (z m₁ m₂ n w₁ w₂)⁻¹ * y m₁ m₂ n w₁ w₂ * z m₁ m₂ n w₁ w₂ =
      FreeGroup.lift ![x m₁ m₂ n w₁ w₂, y m₁ m₂ n w₁ w₂] w₂ := by
  dsimp only [x, y, z]
  rw [← presented_mk_map_castSucc]
  exact conj_eq_mk_of_mul_inv_mem (by simp [abelianTwoGenSemidirectRels])

@[ext] theorem hom_ext {G : Type*} [Group G] {m₁ m₂ n : ℕ} {w₁ w₂ : FreeGroup (Fin 2)}
    {φ₁ φ₂ : AbelianTwoGenSemidirectPres m₁ m₂ n w₁ w₂ →* G}
    (hx : φ₁ (x m₁ m₂ n w₁ w₂) = φ₂ (x m₁ m₂ n w₁ w₂))
    (hy : φ₁ (y m₁ m₂ n w₁ w₂) = φ₂ (y m₁ m₂ n w₁ w₂))
    (hz : φ₁ (z m₁ m₂ n w₁ w₂) = φ₂ (z m₁ m₂ n w₁ w₂)) : φ₁ = φ₂ :=
  hom_ext_fin fun i ↦ by fin_cases i <;> assumption

/-- Universal homomorphism out of `AbelianTwoGenSemidirectPres m₁ m₂ n w₁ w₂` induced by
elements `gx, gy, gz : G` satisfying the defining relations. -/
def lift {G : Type*} [Group G] {m₁ m₂ n : ℕ} {w₁ w₂ : FreeGroup (Fin 2)}
    (gx gy gz : G) (hx : gx ^ m₁ = 1) (hy : gy ^ m₂ = 1) (hxy : gx * gy = gy * gx)
    (hz : gz ^ n = 1)
    (hconjx : gz⁻¹ * gx * gz = FreeGroup.lift ![gx, gy] w₁)
    (hconjy : gz⁻¹ * gy * gz = FreeGroup.lift ![gx, gy] w₂) :
    AbelianTwoGenSemidirectPres m₁ m₂ n w₁ w₂ →* G :=
  PresentedGroup.toGroup (f := ![gx, gy, gz]) (by
    have h0 : ![gx, gy, gz] 0 = gx := rfl
    have h1 : ![gx, gy, gz] 1 = gy := rfl
    have h2 : ![gx, gy, gz] 2 = gz := rfl
    intro r hr
    rcases (mem_abelianTwoGenSemidirectRels_iff m₁ m₂ n w₁ w₂ r).mp hr with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hx]
    · simp [hy]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, h0, h1]
      rw [mul_assoc, mul_assoc, hxy]; group
    · simp [hz]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [h2, h0, lift_vecThree_map_castSucc, hconjx, mul_inv_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [h2, h1, lift_vecThree_map_castSucc, hconjy, mul_inv_cancel])

@[simp, grind =] theorem lift_x {G : Type*} [Group G] {m₁ m₂ n : ℕ} {w₁ w₂ : FreeGroup (Fin 2)}
    (gx gy gz : G) (hx : gx ^ m₁ = 1) (hy : gy ^ m₂ = 1) (hxy : gx * gy = gy * gx)
    (hz : gz ^ n = 1)
    (hconjx : gz⁻¹ * gx * gz = FreeGroup.lift ![gx, gy] w₁)
    (hconjy : gz⁻¹ * gy * gz = FreeGroup.lift ![gx, gy] w₂) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (x m₁ m₂ n w₁ w₂) = gx :=
  PresentedGroup.toGroup.of _

@[simp, grind =] theorem lift_y {G : Type*} [Group G] {m₁ m₂ n : ℕ} {w₁ w₂ : FreeGroup (Fin 2)}
    (gx gy gz : G) (hx : gx ^ m₁ = 1) (hy : gy ^ m₂ = 1) (hxy : gx * gy = gy * gx)
    (hz : gz ^ n = 1)
    (hconjx : gz⁻¹ * gx * gz = FreeGroup.lift ![gx, gy] w₁)
    (hconjy : gz⁻¹ * gy * gz = FreeGroup.lift ![gx, gy] w₂) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (y m₁ m₂ n w₁ w₂) = gy :=
  PresentedGroup.toGroup.of _

@[simp, grind =] theorem lift_z {G : Type*} [Group G] {m₁ m₂ n : ℕ} {w₁ w₂ : FreeGroup (Fin 2)}
    (gx gy gz : G) (hx : gx ^ m₁ = 1) (hy : gy ^ m₂ = 1) (hxy : gx * gy = gy * gx)
    (hz : gz ^ n = 1)
    (hconjx : gz⁻¹ * gx * gz = FreeGroup.lift ![gx, gy] w₁)
    (hconjy : gz⁻¹ * gy * gz = FreeGroup.lift ![gx, gy] w₂) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (z m₁ m₂ n w₁ w₂) = gz :=
  PresentedGroup.toGroup.of _

end AbelianTwoGenSemidirectPres

end AbelianTwoGenSemidirectPresentation

/-! ### Generic `ZMod`-power homomorphisms and cyclic `ZMod n` semidirect product models -/

section SemidirectModels

private lemma pow_mod_eq_pow {G : Type*} [Group G] {g : G} {n : ℕ} (hg : g ^ n = 1) (k : ℕ) :
    g ^ (k % n) = g ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k n]
  rw [pow_add, pow_mul, hg, one_pow, mul_one]

/-- Homomorphism `Multiplicative (ZMod n) →* G` sending `ofAdd 1` to `g` when `g ^ n = 1`. -/
@[expose] def zmodPowHom (n : ℕ) [NeZero n] {G : Type*} [Group G] (g : G) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* G where
  toFun a := g ^ (Multiplicative.toAdd a).val
  map_one' := by simp
  map_mul' a b := by
    have hmod (k : ℕ) : g ^ (k % n) = g ^ k := by
      conv_rhs => rw [← Nat.mod_add_div k n]
      rw [pow_add, pow_mul, hg, one_pow, mul_one]
    simp only [toAdd_mul, ZMod.val_add, hmod, pow_add]

@[simp, grind =] theorem zmodPowHom_ofAdd_one {n : ℕ} [NeZero n] (hn : 1 < n) {G : Type*}
    [Group G] (g : G) (hg : g ^ n = 1) :
    zmodPowHom n g hg (Multiplicative.ofAdd 1) = g := by
  simp [zmodPowHom, (ZMod.val_eq_one hn 1).mpr rfl]

/-- Evaluating `zmodPowHom n g hg` on `Multiplicative.ofAdd (-1)` yields `g⁻¹` when `1 < n`. -/
theorem zmodPowHom_ofAdd_neg_one {n : ℕ} [NeZero n] (hn : 1 < n) {G : Type*}
    [Group G] (g : G) (hg : g ^ n = 1) :
    zmodPowHom n g hg (Multiplicative.ofAdd (-1)) = g⁻¹ := by
  rw [ofAdd_neg, map_inv, zmodPowHom_ofAdd_one hn]

@[simp, grind =] theorem zmodPowHom_ofAdd_natCast {n : ℕ} [NeZero n] (hn : 1 < n) {G : Type*}
    [Group G] (g : G) (hg : g ^ n = 1) (k : ℕ) :
    zmodPowHom n g hg (Multiplicative.ofAdd (k : ZMod n)) = g ^ k := by
  have hk : Multiplicative.ofAdd (k : ZMod n) = (Multiplicative.ofAdd (1 : ZMod n)) ^ k := by
    rw [← ofAdd_nsmul, nsmul_one]
  rw [hk, map_pow, zmodPowHom_ofAdd_one hn]

private lemma ofAdd_one_pow_val {n : ℕ} [NeZero n] (a : ZMod n) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ a.val = Multiplicative.ofAdd a := by
  rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]

/-- Extensionality for homomorphisms out of `Multiplicative (ZMod n)` when `NeZero n`. -/
theorem monoidHom_ext_zmod {n : ℕ} [NeZero n] {H : Type*} [Group H]
    {φ₁ φ₂ : Multiplicative (ZMod n) →* H}
    (h : φ₁ (Multiplicative.ofAdd 1) = φ₂ (Multiplicative.ofAdd 1)) : φ₁ = φ₂ := by
  ext a
  have ha : (Multiplicative.ofAdd (1 : ZMod n)) ^ ZMod.val (Multiplicative.toAdd a) = a := by
    rw [ofAdd_one_pow_val]; rfl
  calc φ₁ a
    _ = φ₁ ((Multiplicative.ofAdd (1 : ZMod n)) ^ ZMod.val (Multiplicative.toAdd a)) := by
        rw [ha]
    _ = φ₂ ((Multiplicative.ofAdd (1 : ZMod n)) ^ ZMod.val (Multiplicative.toAdd a)) := by
        rw [map_pow, map_pow, h]
    _ = φ₂ a := by rw [ha]

/-- Homomorphism `Multiplicative (ZMod m₁ × ZMod m₂) →* G` determined by commuting elements
`gx`, `gy` satisfying `gx ^ m₁ = 1` and `gy ^ m₂ = 1`. -/
@[expose] def zmodProdPowHom (m₁ m₂ : ℕ) [NeZero m₁] [NeZero m₂] {G : Type*} [Group G]
    (gx gy : G) (hx : gx ^ m₁ = 1) (hy : gy ^ m₂ = 1) (hcomm : Commute gx gy) :
    Multiplicative (ZMod m₁ × ZMod m₂) →* G where
  toFun v := gx ^ (Multiplicative.toAdd v).1.val * gy ^ (Multiplicative.toAdd v).2.val
  map_one' := by simp
  map_mul' u v := by
    have hmod₁ (k : ℕ) : gx ^ (k % m₁) = gx ^ k := by
      conv_rhs => rw [← Nat.mod_add_div k m₁]
      rw [pow_add, pow_mul, hx, one_pow, mul_one]
    have hmod₂ (k : ℕ) : gy ^ (k % m₂) = gy ^ k := by
      conv_rhs => rw [← Nat.mod_add_div k m₂]
      rw [pow_add, pow_mul, hy, one_pow, mul_one]
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ZMod.val_add, hmod₁, hmod₂, pow_add]
    calc
      gx ^ (Multiplicative.toAdd u).1.val * gx ^ (Multiplicative.toAdd v).1.val *
          (gy ^ (Multiplicative.toAdd u).2.val * gy ^ (Multiplicative.toAdd v).2.val)
        = gx ^ (Multiplicative.toAdd u).1.val *
            (gx ^ (Multiplicative.toAdd v).1.val * gy ^ (Multiplicative.toAdd u).2.val) *
            gy ^ (Multiplicative.toAdd v).2.val := by group
      _ = gx ^ (Multiplicative.toAdd u).1.val *
            (gy ^ (Multiplicative.toAdd u).2.val * gx ^ (Multiplicative.toAdd v).1.val) *
            gy ^ (Multiplicative.toAdd v).2.val := by rw [(hcomm.pow_pow _ _).eq]
      _ = gx ^ (Multiplicative.toAdd u).1.val * gy ^ (Multiplicative.toAdd u).2.val *
            (gx ^ (Multiplicative.toAdd v).1.val * gy ^ (Multiplicative.toAdd v).2.val) := by
          group

@[simp, grind =] theorem zmodProdPowHom_ofAdd_fst {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {G : Type*} [Group G] (gx gy : G) (hx : gx ^ m₁ = 1) (hy : gy ^ m₂ = 1)
    (hcomm : Commute gx gy) (a : ZMod m₁) :
    zmodProdPowHom m₁ m₂ gx gy hx hy hcomm (Multiplicative.ofAdd (a, 0)) =
      zmodPowHom m₁ gx hx (Multiplicative.ofAdd a) := by
  simp [zmodProdPowHom, zmodPowHom]

@[simp, grind =] theorem zmodProdPowHom_ofAdd_snd {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {G : Type*} [Group G] (gx gy : G) (hx : gx ^ m₁ = 1) (hy : gy ^ m₂ = 1)
    (hcomm : Commute gx gy) (b : ZMod m₂) :
    zmodProdPowHom m₁ m₂ gx gy hx hy hcomm (Multiplicative.ofAdd (0, b)) =
      zmodPowHom m₂ gy hy (Multiplicative.ofAdd b) := by
  simp [zmodProdPowHom, zmodPowHom]

/-- Extensionality for homomorphisms out of `Multiplicative (ZMod m₁ × ZMod m₂)` when
`NeZero m₁` and `NeZero m₂`. -/
theorem monoidHom_ext_zmodProd {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] {H : Type*} [Group H]
    {φ₁ φ₂ : Multiplicative (ZMod m₁ × ZMod m₂) →* H}
    (h10 : φ₁ (Multiplicative.ofAdd (1, 0)) = φ₂ (Multiplicative.ofAdd (1, 0)))
    (h01 : φ₁ (Multiplicative.ofAdd (0, 1)) = φ₂ (Multiplicative.ofAdd (0, 1))) :
    φ₁ = φ₂ := by
  ext v
  have hpair : (Multiplicative.toAdd v).1.val • ((1 : ZMod m₁), (0 : ZMod m₂)) +
      (Multiplicative.toAdd v).2.val • ((0 : ZMod m₁), (1 : ZMod m₂)) =
      Multiplicative.toAdd v := by
    ext <;> simp
  have hv : (Multiplicative.ofAdd ((1 : ZMod m₁), (0 : ZMod m₂))) ^
        (Multiplicative.toAdd v).1.val *
      (Multiplicative.ofAdd ((0 : ZMod m₁), (1 : ZMod m₂))) ^
        (Multiplicative.toAdd v).2.val = v := by
    rw [← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add, hpair]; rfl
  calc φ₁ v
    _ = φ₁ ((Multiplicative.ofAdd ((1 : ZMod m₁), (0 : ZMod m₂))) ^
          (Multiplicative.toAdd v).1.val *
          (Multiplicative.ofAdd ((0 : ZMod m₁), (1 : ZMod m₂))) ^
          (Multiplicative.toAdd v).2.val) := by rw [hv]
    _ = φ₂ ((Multiplicative.ofAdd ((1 : ZMod m₁), (0 : ZMod m₂))) ^
          (Multiplicative.toAdd v).1.val *
          (Multiplicative.ofAdd ((0 : ZMod m₁), (1 : ZMod m₂))) ^
          (Multiplicative.toAdd v).2.val) := by simp only [map_mul, map_pow, h10, h01]
    _ = φ₂ v := by rw [hv]

/-- Semidirect product lift compatibility on `Multiplicative (ZMod n)` from the conjugation
identity at generator `Multiplicative.ofAdd 1`. -/
theorem semidirect_lift_compat_zmod {n : ℕ} [NeZero n] {N H : Type*} [Group N] [Group H]
    {φ : Multiplicative (ZMod n) →* MulAut N}
    (fn : N →* H) (fg : Multiplicative (ZMod n) →* H)
    (h1 : ∀ x : N,
      (fg (Multiplicative.ofAdd 1))⁻¹ * fn x * fg (Multiplicative.ofAdd 1) =
        fn ((φ (Multiplicative.ofAdd 1))⁻¹ x)) :
    ∀ w : Multiplicative (ZMod n),
      fn.comp (φ w).toMonoidHom = (MulAut.conj (fg w)).toMonoidHom.comp fn := by
  have hstep : ∀ y : N,
      fn (φ (Multiplicative.ofAdd 1) y) =
        fg (Multiplicative.ofAdd 1) * fn y * (fg (Multiplicative.ofAdd 1))⁻¹ := by
    intro y; have hy := h1 (φ (Multiplicative.ofAdd 1) y); rw [MulAut.inv_apply_self] at hy
    rw [← hy]; group
  have hpow : ∀ (k : ℕ) (y : N),
      fn (((φ (Multiplicative.ofAdd 1)) ^ k) y) =
        (fg (Multiplicative.ofAdd 1)) ^ k * fn y * ((fg (Multiplicative.ofAdd 1)) ^ k)⁻¹ := by
    intro k; induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [pow_succ', MulAut.mul_apply, hstep, ih, pow_succ']; group
  intro w; ext y
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  have hw : (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd w).val = w := by
    rw [ofAdd_one_pow_val, ofAdd_toAdd]
  rw [← hw, map_pow, map_pow]
  exact hpow (Multiplicative.toAdd w).val y

private lemma addEquiv_symm_iterate_eq_of_iterate {A : Type*} [AddGroup A] {n : ℕ}
    (α : A ≃+ A) (hα : ∀ a : A, (α^[n]) a = a) (a : A) :
    (α.symm^[n]) a = a := by
  have hcomm : ∀ k : ℕ, (α^[k]) ((α.symm^[k]) a) = a := by
    intro k
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        AddEquiv.apply_symm_apply]
      exact ih a
  have h := hα ((α.symm^[n]) a)
  rw [hcomm n] at h
  exact h.symm

/-- An additive automorphism $\alpha$ satisfying $\alpha^n = \mathrm{id}$ induces an
$n$-th-power-one multiplicative automorphism `AddEquiv.toMultiplicative α.symm` on
`Multiplicative A`. -/
theorem addEquiv_symm_pow_eq_one {A : Type*} [AddGroup A] {n : ℕ} (α : A ≃+ A)
    (hα : ∀ a : A, (α^[n]) a = a) :
    (AddEquiv.toMultiplicative α.symm : MulAut (Multiplicative A)) ^ n = 1 := by
  ext x
  have hpow : ∀ (k : ℕ) (y : Multiplicative A),
      ((AddEquiv.toMultiplicative α.symm : MulAut (Multiplicative A)) ^ k) y =
        Multiplicative.ofAdd ((α.symm^[k]) (Multiplicative.toAdd y)) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ', MulAut.mul_apply, ih, Function.iterate_succ_apply']
      rfl
  rw [hpow n x, addEquiv_symm_iterate_eq_of_iterate α hα, ofAdd_toAdd]
  rfl

/-- Group homomorphism `Multiplicative (ZMod n) →* MulAut (Multiplicative A)` associated to an
additive automorphism $\alpha : A \simeq_+ A$ satisfying $\alpha^n = \mathrm{id}$, sending
`Multiplicative.ofAdd 1` to `AddEquiv.toMultiplicative α.symm`. -/
@[expose] def zmodAction (n : ℕ) [NeZero n] {A : Type*} [AddGroup A] (α : A ≃+ A)
    (hα : ∀ a : A, (α^[n]) a = a) :
    Multiplicative (ZMod n) →* MulAut (Multiplicative A) :=
  zmodPowHom n (AddEquiv.toMultiplicative α.symm) (addEquiv_symm_pow_eq_one α hα)

@[simp, grind =] theorem zmodAction_ofAdd_one {n : ℕ} [NeZero n] (hn : 1 < n) {A : Type*}
    [AddGroup A] (α : A ≃+ A) (hα : ∀ a : A, (α^[n]) a = a) :
    zmodAction n α hα (Multiplicative.ofAdd 1) = AddEquiv.toMultiplicative α.symm :=
  zmodPowHom_ofAdd_one hn _ _

@[simp, grind =] theorem zmodAction_ofAdd_natCast_apply {n : ℕ} [NeZero n] (hn : 1 < n)
    {A : Type*} [AddGroup A] (α : A ≃+ A) (hα : ∀ a : A, (α^[n]) a = a) (k : ℕ) (a : A) :
    zmodAction n α hα (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd ((α.symm^[k]) a) := by
  rw [zmodAction, zmodPowHom_ofAdd_natCast hn]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, Function.iterate_succ_apply']
    rfl

@[simp, grind =] theorem inr_ofAdd_one_inv_mul_inl_mul_inr_ofAdd_one_zmod {n : ℕ} [NeZero n]
    (hn : 1 < n) {A : Type*} [AddGroup A] (α : A ≃+ A) (hα : ∀ a : A, (α^[n]) a = a)
    (a : A) :
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod n)) :
        Multiplicative A ⋊[zmodAction n α hα] Multiplicative (ZMod n))⁻¹ *
      SemidirectProduct.inl (Multiplicative.ofAdd a) *
      SemidirectProduct.inr (Multiplicative.ofAdd 1) =
      SemidirectProduct.inl (Multiplicative.ofAdd (α a)) := by
  have h := SemidirectProduct.inl_aut_inv (N := Multiplicative A) (G := Multiplicative (ZMod n))
    (φ := zmodAction n α hα) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd a)
  rw [zmodAction_ofAdd_one hn] at h
  have hinv : (AddEquiv.toMultiplicative α.symm : MulAut (Multiplicative A))⁻¹
      (Multiplicative.ofAdd a) = Multiplicative.ofAdd (α a) := by
    rw [MulAut.inv_apply]; rfl
  rw [hinv, map_inv] at h
  exact h.symm

/-- Group homomorphism `Multiplicative (ZMod 4) →* MulAut (Multiplicative A)` associated to an
additive automorphism $\alpha : A \simeq_+ A$ of order dividing $4$, sending
`Multiplicative.ofAdd 1` to `AddEquiv.toMultiplicative α.symm`. -/
abbrev zmodFourAction {A : Type*} [AddGroup A] (α : A ≃+ A)
    (hα : ∀ a : A, α (α (α (α a))) = a) :
    Multiplicative (ZMod 4) →* MulAut (Multiplicative A) :=
  zmodAction 4 α hα

@[simp, grind =] theorem zmodFourAction_ofAdd_one {A : Type*} [AddGroup A] (α : A ≃+ A)
    (hα : ∀ a : A, α (α (α (α a))) = a) :
    zmodFourAction α hα (Multiplicative.ofAdd 1) = AddEquiv.toMultiplicative α.symm :=
  zmodAction_ofAdd_one (n := 4) (by decide) α hα

@[simp, grind =] theorem zmodFourAction_ofAdd_two_apply {A : Type*} [AddGroup A] (α : A ≃+ A)
    (hα : ∀ a : A, α (α (α (α a))) = a) (a : A) :
    zmodFourAction α hα (Multiplicative.ofAdd 2) (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd (α.symm (α.symm a)) := by
  simpa using zmodAction_ofAdd_natCast_apply (n := 4) (by decide) α hα 2 a

@[simp, grind =] theorem zmodFourAction_ofAdd_three_apply {A : Type*} [AddGroup A] (α : A ≃+ A)
    (hα : ∀ a : A, α (α (α (α a))) = a) (a : A) :
    zmodFourAction α hα (Multiplicative.ofAdd 3) (Multiplicative.ofAdd a) =
      Multiplicative.ofAdd (α a) := by
  have h3 := zmodAction_ofAdd_natCast_apply (n := 4) (by decide) α hα 3 a
  have hsymm : α.symm (α.symm (α.symm a)) = α a := by
    have h := hα (α.symm (α.symm (α.symm a)))
    simpa using h.symm
  simpa [hsymm] using h3

@[simp, grind =] theorem inr_ofAdd_one_inv_mul_inl_mul_inr_ofAdd_one {A : Type*} [AddGroup A]
    (α : A ≃+ A) (hα : ∀ a : A, α (α (α (α a))) = a) (a : A) :
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod 4)) :
        Multiplicative A ⋊[zmodFourAction α hα] Multiplicative (ZMod 4))⁻¹ *
      SemidirectProduct.inl (Multiplicative.ofAdd a) *
      SemidirectProduct.inr (Multiplicative.ofAdd 1) =
      SemidirectProduct.inl (Multiplicative.ofAdd (α a)) :=
  inr_ofAdd_one_inv_mul_inl_mul_inr_ofAdd_one_zmod (n := 4) (by decide) α hα a

/-- Congruence `(f ^ 2 + 1) % n = 0` yields `(f : ZMod n) ^ 2 = -1`. -/
theorem zmod_sq_eq_neg_one {n f : ℕ} (hf : (f ^ 2 + 1) % n = 0) : (f : ZMod n) ^ 2 = -1 := by
  have hdvd : n ∣ f ^ 2 + 1 := Nat.dvd_of_mod_eq_zero hf
  have h0 : ((f ^ 2 + 1 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff (f ^ 2 + 1) n).mpr hdvd
  push_cast at h0
  exact eq_neg_of_add_eq_zero_left h0

/-! ### General metacyclic semidirect product isomorphism -/

/-- Additive automorphism $a \mapsto f \cdot a$ of `ZMod m` when $n > 0$ and
$(f : \mathbb{Z}/m\mathbb{Z})^n = 1$, with inverse $a \mapsto f^{n - 1} \cdot a$. -/
@[expose] def metacyclicAut (m n f : ℕ) (hn : 0 < n) (hf : (f : ZMod m) ^ n = 1) :
    ZMod m ≃+ ZMod m where
  toFun a := (f : ZMod m) * a
  invFun a := (f : ZMod m) ^ (n - 1) * a
  left_inv a := by
    calc (f : ZMod m) ^ (n - 1) * ((f : ZMod m) * a)
      _ = (f : ZMod m) ^ (n - 1 + 1) * a := by rw [← mul_assoc, ← pow_succ]
      _ = (f : ZMod m) ^ n * a := by rw [Nat.sub_add_cancel hn]
      _ = a := by rw [hf, one_mul]
  right_inv a := by
    calc (f : ZMod m) * ((f : ZMod m) ^ (n - 1) * a)
      _ = (f : ZMod m) ^ (n - 1 + 1) * a := by rw [← mul_assoc, ← pow_succ']
      _ = (f : ZMod m) ^ n * a := by rw [Nat.sub_add_cancel hn]
      _ = a := by rw [hf, one_mul]
  map_add' a b := mul_add _ a b

@[simp, grind =] theorem metacyclicAut_apply (m n f : ℕ) (hn : 0 < n) (hf : (f : ZMod m) ^ n = 1)
    (a : ZMod m) : metacyclicAut m n f hn hf a = (f : ZMod m) * a := rfl

@[simp, grind =] theorem metacyclicAut_symm_apply (m n f : ℕ) (hn : 0 < n)
    (hf : (f : ZMod m) ^ n = 1) (a : ZMod m) :
    (metacyclicAut m n f hn hf).symm a = (f : ZMod m) ^ (n - 1) * a := rfl

/-- The `n`-th iterate of `metacyclicAut m n f hn hf` is the identity on `ZMod m`. -/
theorem metacyclicAut_iterate (m n f : ℕ) (hn : 0 < n) (hf : (f : ZMod m) ^ n = 1)
    (a : ZMod m) : ((metacyclicAut m n f hn hf)^[n]) a = a := by
  have hpow : ∀ k : ℕ, ((metacyclicAut m n f hn hf)^[k]) a = (f : ZMod m) ^ k * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change (f : ZMod m) * ((f : ZMod m) ^ k * a) = _
      rw [← mul_assoc, ← pow_succ']
  rw [hpow n, hf, one_mul]

/-- Split metacyclic semidirect product
$(\mathbb{Z}/m\mathbb{Z}) \rtimes (\mathbb{Z}/n\mathbb{Z})$ associated to `metacyclicAut`. -/
abbrev SemidirectMetacyclic (m n f : ℕ) [NeZero n] (hn : 0 < n)
    (hf : (f : ZMod m) ^ n = 1) : Type :=
  Multiplicative (ZMod m) ⋊[zmodAction n (metacyclicAut m n f hn hf)
    (metacyclicAut_iterate m n f hn hf)] Multiplicative (ZMod n)

private def metacyclicToModel {m n f : ℕ} [NeZero n] (hn : 1 < n)
    (α : ZMod m ≃+ ZMod m) (hα : ∀ a : ZMod m, (α^[n]) a = a) (hα1 : α 1 = (f : ZMod m)) :
    MetacyclicPres m n f →*
      Multiplicative (ZMod m) ⋊[zmodAction n α hα] Multiplicative (ZMod n) :=
  MetacyclicPres.lift (SemidirectProduct.inl (Multiplicative.ofAdd 1))
    (SemidirectProduct.inr (Multiplicative.ofAdd 1))
    (by rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one])
    (by rw [← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero, map_one])
    (by
      rw [inr_ofAdd_one_inv_mul_inl_mul_inr_ofAdd_one_zmod hn, hα1, ← map_pow,
        ← ofAdd_nsmul, nsmul_one])

private def metacyclicOfModel {m n f : ℕ} [NeZero m] [NeZero n] (hm : 1 < m) (hn : 1 < n)
    (α : ZMod m ≃+ ZMod m) (hα : ∀ a : ZMod m, (α^[n]) a = a) (hα1 : α 1 = (f : ZMod m)) :
    Multiplicative (ZMod m) ⋊[zmodAction n α hα] Multiplicative (ZMod n) →*
      MetacyclicPres m n f :=
  let fn : Multiplicative (ZMod m) →* MetacyclicPres m n f :=
    zmodPowHom m (MetacyclicPres.x m n f) (MetacyclicPres.x_pow m n f)
  let fg : Multiplicative (ZMod n) →* MetacyclicPres m n f :=
    zmodPowHom n (MetacyclicPres.z m n f) (MetacyclicPres.z_pow m n f)
  SemidirectProduct.lift fn fg (semidirect_lift_compat_zmod fn fg (by
    have hhom : (MulAut.conj (fg (Multiplicative.ofAdd 1))⁻¹).toMonoidHom.comp fn =
        fn.comp ((zmodAction n α hα (Multiplicative.ofAdd 1))⁻¹).toMonoidHom := by
      refine monoidHom_ext_zmod ?_
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
        zmodAction_ofAdd_one hn]
      change (fg (Multiplicative.ofAdd 1))⁻¹ * fn (Multiplicative.ofAdd 1) *
          fg (Multiplicative.ofAdd 1) = fn (Multiplicative.ofAdd (α 1))
      rw [zmodPowHom_ofAdd_one hn, zmodPowHom_ofAdd_one hm,
        MetacyclicPres.z_inv_mul_x_mul_z, hα1, zmodPowHom_ofAdd_natCast hm]
    intro a
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      using DFunLike.congr_fun hhom a))

/-- Explicit group isomorphism between the two-generator presentation `MetacyclicPres m n f` and
the cyclic semidirect product `Multiplicative (ZMod m) ⋊[zmodAction n α hα] Multiplicative (ZMod n)`
for any additive automorphism `α : ZMod m ≃+ ZMod m` satisfying `α^[n] = id` and `α 1 = f`
when `1 < m` and `1 < n`. -/
def metacyclicMulEquivOfAut {m n f : ℕ} [NeZero n] (hm : 1 < m) (hn : 1 < n)
    (α : ZMod m ≃+ ZMod m) (hα : ∀ a : ZMod m, (α^[n]) a = a) (hα1 : α 1 = (f : ZMod m)) :
    MetacyclicPres m n f ≃*
      Multiplicative (ZMod m) ⋊[zmodAction n α hα] Multiplicative (ZMod n) :=
  let _ : NeZero m := ⟨by omega⟩
  MonoidHom.toMulEquiv (metacyclicToModel hn α hα hα1) (metacyclicOfModel hm hn α hα hα1)
    (MetacyclicPres.hom_ext
      (by
        change metacyclicOfModel hm hn α hα hα1
            (metacyclicToModel hn α hα hα1 (MetacyclicPres.x m n f)) =
          MetacyclicPres.x m n f
        simp only [metacyclicToModel, MetacyclicPres.lift_x, metacyclicOfModel,
          SemidirectProduct.lift_inl, zmodPowHom_ofAdd_one hm])
      (by
        change metacyclicOfModel hm hn α hα hα1
            (metacyclicToModel hn α hα hα1 (MetacyclicPres.z m n f)) =
          MetacyclicPres.z m n f
        simp only [metacyclicToModel, MetacyclicPres.lift_z, metacyclicOfModel,
          SemidirectProduct.lift_inr, zmodPowHom_ofAdd_one hn]))
    (SemidirectProduct.hom_ext
      (monoidHom_ext_zmod (by
        change metacyclicToModel hn α hα hα1
            (metacyclicOfModel hm hn α hα hα1 (SemidirectProduct.inl (Multiplicative.ofAdd 1))) =
          SemidirectProduct.inl (Multiplicative.ofAdd 1)
        simp only [metacyclicOfModel, SemidirectProduct.lift_inl, zmodPowHom_ofAdd_one hm,
          metacyclicToModel, MetacyclicPres.lift_x]))
      (monoidHom_ext_zmod (by
        change metacyclicToModel hn α hα hα1
            (metacyclicOfModel hm hn α hα hα1 (SemidirectProduct.inr (Multiplicative.ofAdd 1))) =
          SemidirectProduct.inr (Multiplicative.ofAdd 1)
        simp only [metacyclicOfModel, SemidirectProduct.lift_inr, zmodPowHom_ofAdd_one hn,
          metacyclicToModel, MetacyclicPres.lift_z])))

@[simp, grind =] theorem metacyclicMulEquivOfAut_apply_x {m n f : ℕ} [NeZero n] (hm : 1 < m)
    (hn : 1 < n) (α : ZMod m ≃+ ZMod m) (hα : ∀ a : ZMod m, (α^[n]) a = a)
    (hα1 : α 1 = (f : ZMod m)) :
    metacyclicMulEquivOfAut hm hn α hα hα1 (MetacyclicPres.x m n f) =
      SemidirectProduct.inl (Multiplicative.ofAdd 1) := by
  change metacyclicToModel hn α hα hα1 (MetacyclicPres.x m n f) = _
  simp [metacyclicToModel]

@[simp, grind =] theorem metacyclicMulEquivOfAut_apply_z {m n f : ℕ} [NeZero n] (hm : 1 < m)
    (hn : 1 < n) (α : ZMod m ≃+ ZMod m) (hα : ∀ a : ZMod m, (α^[n]) a = a)
    (hα1 : α 1 = (f : ZMod m)) :
    metacyclicMulEquivOfAut hm hn α hα hα1 (MetacyclicPres.z m n f) =
      SemidirectProduct.inr (Multiplicative.ofAdd 1) := by
  change metacyclicToModel hn α hα hα1 (MetacyclicPres.z m n f) = _
  simp [metacyclicToModel]

@[simp, grind =] theorem metacyclicMulEquivOfAut_symm_apply {m n f : ℕ} [NeZero n] (hm : 1 < m)
    (hn : 1 < n) (α : ZMod m ≃+ ZMod m) (hα : ∀ a : ZMod m, (α^[n]) a = a)
    (hα1 : α 1 = (f : ZMod m))
    (g : Multiplicative (ZMod m) ⋊[zmodAction n α hα] Multiplicative (ZMod n)) :
    (metacyclicMulEquivOfAut hm hn α hα hα1).symm g =
      (MetacyclicPres.x m n f) ^ (Multiplicative.toAdd g.left).val *
        (MetacyclicPres.z m n f) ^ (Multiplicative.toAdd g.right).val := by
  let _ : NeZero m := ⟨by omega⟩
  have hx : (metacyclicMulEquivOfAut hm hn α hα hα1).symm
      (SemidirectProduct.inl (Multiplicative.ofAdd 1)) = MetacyclicPres.x m n f :=
    (metacyclicMulEquivOfAut hm hn α hα hα1).symm_apply_eq.mpr
      (metacyclicMulEquivOfAut_apply_x hm hn α hα hα1).symm
  have hz : (metacyclicMulEquivOfAut hm hn α hα hα1).symm
      (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = MetacyclicPres.z m n f :=
    (metacyclicMulEquivOfAut hm hn α hα hα1).symm_apply_eq.mpr
      (metacyclicMulEquivOfAut_apply_z hm hn α hα hα1).symm
  have hl : (Multiplicative.ofAdd (1 : ZMod m)) ^ (Multiplicative.toAdd g.left).val = g.left := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hr : (Multiplicative.ofAdd (1 : ZMod n)) ^ (Multiplicative.toAdd g.right).val = g.right := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hg : g = (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ZMod m))) ^
        (Multiplicative.toAdd g.left).val *
      (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod n))) ^
        (Multiplicative.toAdd g.right).val := by
    rw [← SemidirectProduct.inl.map_pow, ← SemidirectProduct.inr.map_pow, hl, hr]
    exact (SemidirectProduct.inl_left_mul_inr_right g).symm
  conv_lhs => rw [hg]
  rw [map_mul, map_pow, map_pow, hx, hz]

/-- Explicit group isomorphism `MetacyclicPres m n f ≃* SemidirectMetacyclic m n f hn hf` for
`1 < m`, `1 < n`, and `(f : ZMod m) ^ n = 1`. -/
def metacyclicMulEquiv {m n f : ℕ} [NeZero n] (hm : 1 < m) (hn : 1 < n)
    (hf : (f : ZMod m) ^ n = 1) :
    MetacyclicPres m n f ≃* SemidirectMetacyclic m n f (Nat.zero_lt_of_lt hn) hf :=
  metacyclicMulEquivOfAut hm hn (metacyclicAut m n f (Nat.zero_lt_of_lt hn) hf)
    (metacyclicAut_iterate m n f (Nat.zero_lt_of_lt hn) hf) (by simp)

@[simp, grind =] theorem metacyclicMulEquiv_apply_x {m n f : ℕ} [NeZero n] (hm : 1 < m)
    (hn : 1 < n) (hf : (f : ZMod m) ^ n = 1) :
    metacyclicMulEquiv hm hn hf (MetacyclicPres.x m n f) =
      SemidirectProduct.inl (Multiplicative.ofAdd 1) :=
  metacyclicMulEquivOfAut_apply_x hm hn (metacyclicAut m n f (Nat.zero_lt_of_lt hn) hf)
    (metacyclicAut_iterate m n f (Nat.zero_lt_of_lt hn) hf) (by simp)

@[simp, grind =] theorem metacyclicMulEquiv_apply_z {m n f : ℕ} [NeZero n] (hm : 1 < m)
    (hn : 1 < n) (hf : (f : ZMod m) ^ n = 1) :
    metacyclicMulEquiv hm hn hf (MetacyclicPres.z m n f) =
      SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
  metacyclicMulEquivOfAut_apply_z hm hn (metacyclicAut m n f (Nat.zero_lt_of_lt hn) hf)
    (metacyclicAut_iterate m n f (Nat.zero_lt_of_lt hn) hf) (by simp)

@[simp, grind =] theorem metacyclicMulEquiv_symm_apply {m n f : ℕ} [NeZero n] (hm : 1 < m)
    (hn : 1 < n) (hf : (f : ZMod m) ^ n = 1)
    (g : SemidirectMetacyclic m n f (Nat.zero_lt_of_lt hn) hf) :
    (metacyclicMulEquiv hm hn hf).symm g =
      (MetacyclicPres.x m n f) ^ (Multiplicative.toAdd g.left).val *
        (MetacyclicPres.z m n f) ^ (Multiplicative.toAdd g.right).val :=
  metacyclicMulEquivOfAut_symm_apply hm hn (metacyclicAut m n f (Nat.zero_lt_of_lt hn) hf)
    (metacyclicAut_iterate m n f (Nat.zero_lt_of_lt hn) hf) (by simp) g

end SemidirectModels

end PaperLib.GroupTheory

/-! ### Menon difference set specializations (`IiamsG4`, `IiamsG11`, `IiamsG13`–`IiamsG16`) -/

namespace PaperLib.Combinatorics.MenonDifferenceSet

open PaperLib.GroupTheory

section IiamsGroups

/-- Relator set in `FreeGroup (Fin 2)` presenting
$G_4(p, f) = \langle x, z \mid x^{p^2}, z^4, z^{-1} x z = x^f \rangle$. -/
abbrev iiamsG4Rels (p f : ℕ) : Set (FreeGroup (Fin 2)) :=
  metacyclicRels (p ^ 2) 4 f

@[grind =] theorem mem_iiamsG4Rels_iff (p f : ℕ) (r : FreeGroup (Fin 2)) :
    r ∈ iiamsG4Rels p f ↔
      r = (FreeGroup.of 0) ^ (p ^ 2) ∨ r = (FreeGroup.of 1) ^ 4 ∨
        r = (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * ((FreeGroup.of 0) ^ f)⁻¹ :=
  mem_metacyclicRels_iff (p ^ 2) 4 f r

/-- Two-generator presented group
$G_4(p, f) = \langle x, z \mid x^{p^2}, z^4, z^{-1} x z = x^f \rangle$.
Has order $4p^2$ whenever $p > 0$ and $f^4 \equiv 1 \pmod{p^2}$ (in particular, when $p$ is prime
and $(f^2 + 1) \bmod p^2 = 0$). -/
abbrev IiamsG4 (p f : ℕ) : Type := MetacyclicPres (p ^ 2) 4 f

namespace IiamsG4

/-- First canonical generator `x` of `IiamsG4 p f`. -/
abbrev x (p f : ℕ) : IiamsG4 p f := MetacyclicPres.x (p ^ 2) 4 f

/-- Second canonical generator `z` of `IiamsG4 p f`. -/
abbrev z (p f : ℕ) : IiamsG4 p f := MetacyclicPres.z (p ^ 2) 4 f

@[grind =] theorem x_pow_sq (p f : ℕ) : (x p f) ^ (p ^ 2) = 1 :=
  MetacyclicPres.x_pow (p ^ 2) 4 f

@[grind =] theorem z_pow_four (p f : ℕ) : (z p f) ^ 4 = 1 :=
  MetacyclicPres.z_pow (p ^ 2) 4 f

@[grind =] theorem z_inv_mul_x_mul_z (p f : ℕ) :
    (z p f)⁻¹ * x p f * z p f = (x p f) ^ f :=
  MetacyclicPres.z_inv_mul_x_mul_z (p ^ 2) 4 f

@[ext] theorem hom_ext {G : Type*} [Group G] {p f : ℕ} {φ₁ φ₂ : IiamsG4 p f →* G}
    (hx : φ₁ (x p f) = φ₂ (x p f)) (hz : φ₁ (z p f) = φ₂ (z p f)) : φ₁ = φ₂ :=
  MetacyclicPres.hom_ext hx hz

/-- Universal homomorphism out of `IiamsG4 p f` induced by `gx, gz : G` satisfying the defining
relations. -/
abbrev lift {G : Type*} [Group G] {p f : ℕ} (gx gz : G)
    (hx : gx ^ (p ^ 2) = 1) (hz : gz ^ 4 = 1) (hconj : gz⁻¹ * gx * gz = gx ^ f) :
    IiamsG4 p f →* G :=
  MetacyclicPres.lift gx gz hx hz hconj

@[grind =] theorem lift_x {G : Type*} [Group G] {p f : ℕ} (gx gz : G)
    (hx : gx ^ (p ^ 2) = 1) (hz : gz ^ 4 = 1) (hconj : gz⁻¹ * gx * gz = gx ^ f) :
    lift gx gz hx hz hconj (x p f) = gx :=
  MetacyclicPres.lift_x gx gz hx hz hconj

@[grind =] theorem lift_z {G : Type*} [Group G] {p f : ℕ} (gx gz : G)
    (hx : gx ^ (p ^ 2) = 1) (hz : gz ^ 4 = 1) (hconj : gz⁻¹ * gx * gz = gx ^ f) :
    lift gx gz hx hz hconj (z p f) = gz :=
  MetacyclicPres.lift_z gx gz hx hz hconj

end IiamsG4

/-- Relator set in `FreeGroup (Fin 3)` presenting
$G_{11}(p) = \langle x, y, z \mid x^p, y^p, (x, y), z^4, z^{-1} x z = x, z^{-1} y z = y^{-1}
\rangle$. -/
abbrev iiamsG11Rels (p : ℕ) : Set (FreeGroup (Fin 3)) :=
  abelianTwoGenSemidirectRels p p 4 (FreeGroup.of 0) (FreeGroup.of 1)⁻¹

@[grind =] theorem mem_iiamsG11Rels_iff (p : ℕ) (r : FreeGroup (Fin 3)) :
    r ∈ iiamsG11Rels p ↔
      r = (FreeGroup.of 0) ^ p ∨ r = (FreeGroup.of 1) ^ p ∨
        r = (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 ∨
        r = (FreeGroup.of 2) ^ 4 ∨
        r = (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹ ∨
        r = (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 1 := by
  simp [iiamsG11Rels, abelianTwoGenSemidirectRels]

/-- Presented group $G_{11}(p) =
\langle x, y, z \mid x^p, y^p, (x, y), z^4, z^{-1} x z = x, z^{-1} y z = y^{-1} \rangle$.
Has order $4p^2$ whenever $p > 0$ (in particular, when $p$ is prime). -/
abbrev IiamsG11 (p : ℕ) : Type :=
  AbelianTwoGenSemidirectPres p p 4 (FreeGroup.of 0) (FreeGroup.of 1)⁻¹

namespace IiamsG11

/-- First canonical generator `x` of `IiamsG11 p`. -/
abbrev x (p : ℕ) : IiamsG11 p :=
  AbelianTwoGenSemidirectPres.x p p 4 (FreeGroup.of 0) (FreeGroup.of 1)⁻¹

/-- Second canonical generator `y` of `IiamsG11 p`. -/
abbrev y (p : ℕ) : IiamsG11 p :=
  AbelianTwoGenSemidirectPres.y p p 4 (FreeGroup.of 0) (FreeGroup.of 1)⁻¹

/-- Third canonical generator `z` of `IiamsG11 p`. -/
abbrev z (p : ℕ) : IiamsG11 p :=
  AbelianTwoGenSemidirectPres.z p p 4 (FreeGroup.of 0) (FreeGroup.of 1)⁻¹

@[grind =] theorem x_pow (p : ℕ) : (x p) ^ p = 1 :=
  AbelianTwoGenSemidirectPres.x_pow p p 4 _ _

@[grind =] theorem y_pow (p : ℕ) : (y p) ^ p = 1 :=
  AbelianTwoGenSemidirectPres.y_pow p p 4 _ _

@[grind =] theorem mul_comm_x_y (p : ℕ) : x p * y p = y p * x p :=
  AbelianTwoGenSemidirectPres.mul_comm_x_y p p 4 _ _

/-- Generators `x` and `y` commute. -/
theorem commute_x_y (p : ℕ) : Commute (x p) (y p) := mul_comm_x_y p

@[grind =] theorem z_pow_four (p : ℕ) : (z p) ^ 4 = 1 :=
  AbelianTwoGenSemidirectPres.z_pow p p 4 _ _

@[grind =] theorem z_inv_mul_x_mul_z (p : ℕ) : (z p)⁻¹ * x p * z p = x p := by
  simp [AbelianTwoGenSemidirectPres.z_inv_mul_x_mul_z]

@[grind =] theorem z_inv_mul_y_mul_z (p : ℕ) : (z p)⁻¹ * y p * z p = (y p)⁻¹ := by
  simp [AbelianTwoGenSemidirectPres.z_inv_mul_y_mul_z]

@[ext] theorem hom_ext {G : Type*} [Group G] {p : ℕ} {φ₁ φ₂ : IiamsG11 p →* G}
    (hx : φ₁ (x p) = φ₂ (x p)) (hy : φ₁ (y p) = φ₂ (y p)) (hz : φ₁ (z p) = φ₂ (z p)) :
    φ₁ = φ₂ :=
  AbelianTwoGenSemidirectPres.hom_ext hx hy hz

/-- Universal homomorphism out of `IiamsG11 p` induced by `gx, gy, gz : G` satisfying the
defining relations. -/
abbrev lift {G : Type*} [Group G] {p : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx) (hconjy : gz⁻¹ * gy * gz = gy⁻¹) : IiamsG11 p →* G :=
  AbelianTwoGenSemidirectPres.lift gx gy gz hx hy hxy hz
    (by simpa using hconjx) (by simpa using hconjy)

@[grind =] theorem lift_x {G : Type*} [Group G] {p : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx) (hconjy : gz⁻¹ * gy * gz = gy⁻¹) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (x p) = gx :=
  AbelianTwoGenSemidirectPres.lift_x gx gy gz hx hy hxy hz _ _

@[grind =] theorem lift_y {G : Type*} [Group G] {p : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx) (hconjy : gz⁻¹ * gy * gz = gy⁻¹) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (y p) = gy :=
  AbelianTwoGenSemidirectPres.lift_y gx gy gz hx hy hxy hz _ _

@[grind =] theorem lift_z {G : Type*} [Group G] {p : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx) (hconjy : gz⁻¹ * gy * gz = gy⁻¹) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (z p) = gz :=
  AbelianTwoGenSemidirectPres.lift_z gx gy gz hx hy hxy hz _ _

end IiamsG11

/-- Relator set in `FreeGroup (Fin 3)` presenting
$G_{13}(p) = \langle x, y, z \mid x^p, y^p, (x, y), z^4, z^{-1} x z = y^{-1}, z^{-1} y z = x
\rangle$. -/
abbrev iiamsG13Rels (p : ℕ) : Set (FreeGroup (Fin 3)) :=
  abelianTwoGenSemidirectRels p p 4 (FreeGroup.of 1)⁻¹ (FreeGroup.of 0)

@[grind =] theorem mem_iiamsG13Rels_iff (p : ℕ) (r : FreeGroup (Fin 3)) :
    r ∈ iiamsG13Rels p ↔
      r = (FreeGroup.of 0) ^ p ∨ r = (FreeGroup.of 1) ^ p ∨
        r = (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 ∨
        r = (FreeGroup.of 2) ^ 4 ∨
        r = (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 * FreeGroup.of 2 * FreeGroup.of 1 ∨
        r = (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹ := by
  simp [iiamsG13Rels, abelianTwoGenSemidirectRels]

/-- Presented group $G_{13}(p) =
\langle x, y, z \mid x^p, y^p, (x, y), z^4, z^{-1} x z = y^{-1}, z^{-1} y z = x \rangle$.
Has order $4p^2$ whenever $p > 0$ (in particular, when $p$ is prime). -/
abbrev IiamsG13 (p : ℕ) : Type :=
  AbelianTwoGenSemidirectPres p p 4 (FreeGroup.of 1)⁻¹ (FreeGroup.of 0)

namespace IiamsG13

/-- First canonical generator `x` of `IiamsG13 p`. -/
abbrev x (p : ℕ) : IiamsG13 p :=
  AbelianTwoGenSemidirectPres.x p p 4 (FreeGroup.of 1)⁻¹ (FreeGroup.of 0)

/-- Second canonical generator `y` of `IiamsG13 p`. -/
abbrev y (p : ℕ) : IiamsG13 p :=
  AbelianTwoGenSemidirectPres.y p p 4 (FreeGroup.of 1)⁻¹ (FreeGroup.of 0)

/-- Third canonical generator `z` of `IiamsG13 p`. -/
abbrev z (p : ℕ) : IiamsG13 p :=
  AbelianTwoGenSemidirectPres.z p p 4 (FreeGroup.of 1)⁻¹ (FreeGroup.of 0)

@[grind =] theorem x_pow (p : ℕ) : (x p) ^ p = 1 :=
  AbelianTwoGenSemidirectPres.x_pow p p 4 _ _

@[grind =] theorem y_pow (p : ℕ) : (y p) ^ p = 1 :=
  AbelianTwoGenSemidirectPres.y_pow p p 4 _ _

@[grind =] theorem mul_comm_x_y (p : ℕ) : x p * y p = y p * x p :=
  AbelianTwoGenSemidirectPres.mul_comm_x_y p p 4 _ _

/-- Generators `x` and `y` commute. -/
theorem commute_x_y (p : ℕ) : Commute (x p) (y p) := mul_comm_x_y p

@[grind =] theorem z_pow_four (p : ℕ) : (z p) ^ 4 = 1 :=
  AbelianTwoGenSemidirectPres.z_pow p p 4 _ _

@[grind =] theorem z_inv_mul_x_mul_z (p : ℕ) : (z p)⁻¹ * x p * z p = (y p)⁻¹ := by
  simp [AbelianTwoGenSemidirectPres.z_inv_mul_x_mul_z]

@[grind =] theorem z_inv_mul_y_mul_z (p : ℕ) : (z p)⁻¹ * y p * z p = x p := by
  simp [AbelianTwoGenSemidirectPres.z_inv_mul_y_mul_z]

@[ext] theorem hom_ext {G : Type*} [Group G] {p : ℕ} {φ₁ φ₂ : IiamsG13 p →* G}
    (hx : φ₁ (x p) = φ₂ (x p)) (hy : φ₁ (y p) = φ₂ (y p)) (hz : φ₁ (z p) = φ₂ (z p)) :
    φ₁ = φ₂ :=
  AbelianTwoGenSemidirectPres.hom_ext hx hy hz

/-- Universal homomorphism out of `IiamsG13 p` induced by `gx, gy, gz : G` satisfying the
defining relations. -/
abbrev lift {G : Type*} [Group G] {p : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gy⁻¹) (hconjy : gz⁻¹ * gy * gz = gx) : IiamsG13 p →* G :=
  AbelianTwoGenSemidirectPres.lift gx gy gz hx hy hxy hz
    (by simpa using hconjx) (by simpa using hconjy)

@[grind =] theorem lift_x {G : Type*} [Group G] {p : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gy⁻¹) (hconjy : gz⁻¹ * gy * gz = gx) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (x p) = gx :=
  AbelianTwoGenSemidirectPres.lift_x gx gy gz hx hy hxy hz _ _

@[grind =] theorem lift_y {G : Type*} [Group G] {p : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gy⁻¹) (hconjy : gz⁻¹ * gy * gz = gx) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (y p) = gy :=
  AbelianTwoGenSemidirectPres.lift_y gx gy gz hx hy hxy hz _ _

@[grind =] theorem lift_z {G : Type*} [Group G] {p : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gy⁻¹) (hconjy : gz⁻¹ * gy * gz = gx) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (z p) = gz :=
  AbelianTwoGenSemidirectPres.lift_z gx gy gz hx hy hxy hz _ _

end IiamsG13

/-- Relator set in `FreeGroup (Fin 3)` presenting
$G_{14}(p, f) = \langle x, y, z \mid x^p, y^p, (x, y), z^4, z^{-1} x z = x, z^{-1} y z = y^f
\rangle$. -/
abbrev iiamsG14Rels (p f : ℕ) : Set (FreeGroup (Fin 3)) :=
  abelianTwoGenSemidirectRels p p 4 (FreeGroup.of 0) ((FreeGroup.of 1) ^ f)

@[grind =] theorem mem_iiamsG14Rels_iff (p f : ℕ) (r : FreeGroup (Fin 3)) :
    r ∈ iiamsG14Rels p f ↔
      r = (FreeGroup.of 0) ^ p ∨ r = (FreeGroup.of 1) ^ p ∨
        r = (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 ∨
        r = (FreeGroup.of 2) ^ 4 ∨
        r = (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 * FreeGroup.of 2 * (FreeGroup.of 0)⁻¹ ∨
        r = (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2 * ((FreeGroup.of 1) ^ f)⁻¹ := by
  simp [iiamsG14Rels, abelianTwoGenSemidirectRels]

/-- Presented group $G_{14}(p, f) =
\langle x, y, z \mid x^p, y^p, (x, y), z^4, z^{-1} x z = x, z^{-1} y z = y^f \rangle$.
Has order $4p^2$ whenever $p > 0$ and $f^4 \equiv 1 \pmod p$ (in particular, when $p$ is prime and
$(f^2 + 1) \bmod p = 0$). -/
abbrev IiamsG14 (p f : ℕ) : Type :=
  AbelianTwoGenSemidirectPres p p 4 (FreeGroup.of 0) ((FreeGroup.of 1) ^ f)

namespace IiamsG14

/-- First canonical generator `x` of `IiamsG14 p f`. -/
abbrev x (p f : ℕ) : IiamsG14 p f :=
  AbelianTwoGenSemidirectPres.x p p 4 (FreeGroup.of 0) ((FreeGroup.of 1) ^ f)

/-- Second canonical generator `y` of `IiamsG14 p f`. -/
abbrev y (p f : ℕ) : IiamsG14 p f :=
  AbelianTwoGenSemidirectPres.y p p 4 (FreeGroup.of 0) ((FreeGroup.of 1) ^ f)

/-- Third canonical generator `z` of `IiamsG14 p f`. -/
abbrev z (p f : ℕ) : IiamsG14 p f :=
  AbelianTwoGenSemidirectPres.z p p 4 (FreeGroup.of 0) ((FreeGroup.of 1) ^ f)

@[grind =] theorem x_pow (p f : ℕ) : (x p f) ^ p = 1 :=
  AbelianTwoGenSemidirectPres.x_pow p p 4 _ _

@[grind =] theorem y_pow (p f : ℕ) : (y p f) ^ p = 1 :=
  AbelianTwoGenSemidirectPres.y_pow p p 4 _ _

@[grind =] theorem mul_comm_x_y (p f : ℕ) : x p f * y p f = y p f * x p f :=
  AbelianTwoGenSemidirectPres.mul_comm_x_y p p 4 _ _

/-- Generators `x` and `y` commute. -/
theorem commute_x_y (p f : ℕ) : Commute (x p f) (y p f) := mul_comm_x_y p f

@[grind =] theorem z_pow_four (p f : ℕ) : (z p f) ^ 4 = 1 :=
  AbelianTwoGenSemidirectPres.z_pow p p 4 _ _

@[grind =] theorem z_inv_mul_x_mul_z (p f : ℕ) : (z p f)⁻¹ * x p f * z p f = x p f := by
  simp [AbelianTwoGenSemidirectPres.z_inv_mul_x_mul_z]

@[grind =] theorem z_inv_mul_y_mul_z (p f : ℕ) :
    (z p f)⁻¹ * y p f * z p f = (y p f) ^ f := by
  simp [AbelianTwoGenSemidirectPres.z_inv_mul_y_mul_z]

@[ext] theorem hom_ext {G : Type*} [Group G] {p f : ℕ} {φ₁ φ₂ : IiamsG14 p f →* G}
    (hx : φ₁ (x p f) = φ₂ (x p f)) (hy : φ₁ (y p f) = φ₂ (y p f))
    (hz : φ₁ (z p f) = φ₂ (z p f)) : φ₁ = φ₂ :=
  AbelianTwoGenSemidirectPres.hom_ext hx hy hz

/-- Universal homomorphism out of `IiamsG14 p f` induced by `gx, gy, gz : G` satisfying the
defining relations. -/
abbrev lift {G : Type*} [Group G] {p f : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx) (hconjy : gz⁻¹ * gy * gz = gy ^ f) : IiamsG14 p f →* G :=
  AbelianTwoGenSemidirectPres.lift gx gy gz hx hy hxy hz
    (by simpa using hconjx) (by simpa using hconjy)

@[grind =] theorem lift_x {G : Type*} [Group G] {p f : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx) (hconjy : gz⁻¹ * gy * gz = gy ^ f) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (x p f) = gx :=
  AbelianTwoGenSemidirectPres.lift_x gx gy gz hx hy hxy hz _ _

@[grind =] theorem lift_y {G : Type*} [Group G] {p f : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx) (hconjy : gz⁻¹ * gy * gz = gy ^ f) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (y p f) = gy :=
  AbelianTwoGenSemidirectPres.lift_y gx gy gz hx hy hxy hz _ _

@[grind =] theorem lift_z {G : Type*} [Group G] {p f : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx) (hconjy : gz⁻¹ * gy * gz = gy ^ f) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (z p f) = gz :=
  AbelianTwoGenSemidirectPres.lift_z gx gy gz hx hy hxy hz _ _

end IiamsG14

/-- Relator set in `FreeGroup (Fin 3)` presenting
$G_{15}(p, f) = \langle x, y, z \mid x^p, y^p, (x, y), z^4, z^{-1} x z = x^{-1}, z^{-1} y z = y^f
\rangle$. -/
abbrev iiamsG15Rels (p f : ℕ) : Set (FreeGroup (Fin 3)) :=
  abelianTwoGenSemidirectRels p p 4 (FreeGroup.of 0)⁻¹ ((FreeGroup.of 1) ^ f)

@[grind =] theorem mem_iiamsG15Rels_iff (p f : ℕ) (r : FreeGroup (Fin 3)) :
    r ∈ iiamsG15Rels p f ↔
      r = (FreeGroup.of 0) ^ p ∨ r = (FreeGroup.of 1) ^ p ∨
        r = (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 ∨
        r = (FreeGroup.of 2) ^ 4 ∨
        r = (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 * FreeGroup.of 2 * FreeGroup.of 0 ∨
        r = (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2 * ((FreeGroup.of 1) ^ f)⁻¹ := by
  simp [iiamsG15Rels, abelianTwoGenSemidirectRels]

/-- Presented group $G_{15}(p, f) =
\langle x, y, z \mid x^p, y^p, (x, y), z^4, z^{-1} x z = x^{-1}, z^{-1} y z = y^f \rangle$.
Has order $4p^2$ whenever $p > 0$ and $f^4 \equiv 1 \pmod p$ (in particular, when $p$ is prime and
$(f^2 + 1) \bmod p = 0$). -/
abbrev IiamsG15 (p f : ℕ) : Type :=
  AbelianTwoGenSemidirectPres p p 4 (FreeGroup.of 0)⁻¹ ((FreeGroup.of 1) ^ f)

namespace IiamsG15

/-- First canonical generator `x` of `IiamsG15 p f`. -/
abbrev x (p f : ℕ) : IiamsG15 p f :=
  AbelianTwoGenSemidirectPres.x p p 4 (FreeGroup.of 0)⁻¹ ((FreeGroup.of 1) ^ f)

/-- Second canonical generator `y` of `IiamsG15 p f`. -/
abbrev y (p f : ℕ) : IiamsG15 p f :=
  AbelianTwoGenSemidirectPres.y p p 4 (FreeGroup.of 0)⁻¹ ((FreeGroup.of 1) ^ f)

/-- Third canonical generator `z` of `IiamsG15 p f`. -/
abbrev z (p f : ℕ) : IiamsG15 p f :=
  AbelianTwoGenSemidirectPres.z p p 4 (FreeGroup.of 0)⁻¹ ((FreeGroup.of 1) ^ f)

@[grind =] theorem x_pow (p f : ℕ) : (x p f) ^ p = 1 :=
  AbelianTwoGenSemidirectPres.x_pow p p 4 _ _

@[grind =] theorem y_pow (p f : ℕ) : (y p f) ^ p = 1 :=
  AbelianTwoGenSemidirectPres.y_pow p p 4 _ _

@[grind =] theorem mul_comm_x_y (p f : ℕ) : x p f * y p f = y p f * x p f :=
  AbelianTwoGenSemidirectPres.mul_comm_x_y p p 4 _ _

/-- Generators `x` and `y` commute. -/
theorem commute_x_y (p f : ℕ) : Commute (x p f) (y p f) := mul_comm_x_y p f

@[grind =] theorem z_pow_four (p f : ℕ) : (z p f) ^ 4 = 1 :=
  AbelianTwoGenSemidirectPres.z_pow p p 4 _ _

@[grind =] theorem z_inv_mul_x_mul_z (p f : ℕ) : (z p f)⁻¹ * x p f * z p f = (x p f)⁻¹ := by
  simp [AbelianTwoGenSemidirectPres.z_inv_mul_x_mul_z]

@[grind =] theorem z_inv_mul_y_mul_z (p f : ℕ) :
    (z p f)⁻¹ * y p f * z p f = (y p f) ^ f := by
  simp [AbelianTwoGenSemidirectPres.z_inv_mul_y_mul_z]

@[ext] theorem hom_ext {G : Type*} [Group G] {p f : ℕ} {φ₁ φ₂ : IiamsG15 p f →* G}
    (hx : φ₁ (x p f) = φ₂ (x p f)) (hy : φ₁ (y p f) = φ₂ (y p f))
    (hz : φ₁ (z p f) = φ₂ (z p f)) : φ₁ = φ₂ :=
  AbelianTwoGenSemidirectPres.hom_ext hx hy hz

/-- Universal homomorphism out of `IiamsG15 p f` induced by `gx, gy, gz : G` satisfying the
defining relations. -/
abbrev lift {G : Type*} [Group G] {p f : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx⁻¹) (hconjy : gz⁻¹ * gy * gz = gy ^ f) : IiamsG15 p f →* G :=
  AbelianTwoGenSemidirectPres.lift gx gy gz hx hy hxy hz
    (by simpa using hconjx) (by simpa using hconjy)

@[grind =] theorem lift_x {G : Type*} [Group G] {p f : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx⁻¹) (hconjy : gz⁻¹ * gy * gz = gy ^ f) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (x p f) = gx :=
  AbelianTwoGenSemidirectPres.lift_x gx gy gz hx hy hxy hz _ _

@[grind =] theorem lift_y {G : Type*} [Group G] {p f : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx⁻¹) (hconjy : gz⁻¹ * gy * gz = gy ^ f) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (y p f) = gy :=
  AbelianTwoGenSemidirectPres.lift_y gx gy gz hx hy hxy hz _ _

@[grind =] theorem lift_z {G : Type*} [Group G] {p f : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx⁻¹) (hconjy : gz⁻¹ * gy * gz = gy ^ f) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (z p f) = gz :=
  AbelianTwoGenSemidirectPres.lift_z gx gy gz hx hy hxy hz _ _

end IiamsG15

/-- Relator set in `FreeGroup (Fin 3)` presenting
$G_{16}(p, f) = \langle x, y, z \mid x^p, y^p, (x, y), z^4, z^{-1} x z = x^f, z^{-1} y z = y^f
\rangle$. -/
abbrev iiamsG16Rels (p f : ℕ) : Set (FreeGroup (Fin 3)) :=
  abelianTwoGenSemidirectRels p p 4 ((FreeGroup.of 0) ^ f) ((FreeGroup.of 1) ^ f)

@[grind =] theorem mem_iiamsG16Rels_iff (p f : ℕ) (r : FreeGroup (Fin 3)) :
    r ∈ iiamsG16Rels p f ↔
      r = (FreeGroup.of 0) ^ p ∨ r = (FreeGroup.of 1) ^ p ∨
        r = (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 ∨
        r = (FreeGroup.of 2) ^ 4 ∨
        r = (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 * FreeGroup.of 2 * ((FreeGroup.of 0) ^ f)⁻¹ ∨
        r = (FreeGroup.of 2)⁻¹ * FreeGroup.of 1 * FreeGroup.of 2 * ((FreeGroup.of 1) ^ f)⁻¹ := by
  simp [iiamsG16Rels, abelianTwoGenSemidirectRels]

/-- Presented group $G_{16}(p, f) =
\langle x, y, z \mid x^p, y^p, (x, y), z^4, z^{-1} x z = x^f, z^{-1} y z = y^f \rangle$.
Has order $4p^2$ whenever $p > 0$ and $f^4 \equiv 1 \pmod p$ (in particular, when $p$ is prime and
$(f^2 + 1) \bmod p = 0$). -/
abbrev IiamsG16 (p f : ℕ) : Type :=
  AbelianTwoGenSemidirectPres p p 4 ((FreeGroup.of 0) ^ f) ((FreeGroup.of 1) ^ f)

namespace IiamsG16

/-- First canonical generator `x` of `IiamsG16 p f`. -/
abbrev x (p f : ℕ) : IiamsG16 p f :=
  AbelianTwoGenSemidirectPres.x p p 4 ((FreeGroup.of 0) ^ f) ((FreeGroup.of 1) ^ f)

/-- Second canonical generator `y` of `IiamsG16 p f`. -/
abbrev y (p f : ℕ) : IiamsG16 p f :=
  AbelianTwoGenSemidirectPres.y p p 4 ((FreeGroup.of 0) ^ f) ((FreeGroup.of 1) ^ f)

/-- Third canonical generator `z` of `IiamsG16 p f`. -/
abbrev z (p f : ℕ) : IiamsG16 p f :=
  AbelianTwoGenSemidirectPres.z p p 4 ((FreeGroup.of 0) ^ f) ((FreeGroup.of 1) ^ f)

@[grind =] theorem x_pow (p f : ℕ) : (x p f) ^ p = 1 :=
  AbelianTwoGenSemidirectPres.x_pow p p 4 _ _

@[grind =] theorem y_pow (p f : ℕ) : (y p f) ^ p = 1 :=
  AbelianTwoGenSemidirectPres.y_pow p p 4 _ _

@[grind =] theorem mul_comm_x_y (p f : ℕ) : x p f * y p f = y p f * x p f :=
  AbelianTwoGenSemidirectPres.mul_comm_x_y p p 4 _ _

/-- Generators `x` and `y` commute. -/
theorem commute_x_y (p f : ℕ) : Commute (x p f) (y p f) := mul_comm_x_y p f

@[grind =] theorem z_pow_four (p f : ℕ) : (z p f) ^ 4 = 1 :=
  AbelianTwoGenSemidirectPres.z_pow p p 4 _ _

@[grind =] theorem z_inv_mul_x_mul_z (p f : ℕ) :
    (z p f)⁻¹ * x p f * z p f = (x p f) ^ f := by
  simp [AbelianTwoGenSemidirectPres.z_inv_mul_x_mul_z]

@[grind =] theorem z_inv_mul_y_mul_z (p f : ℕ) :
    (z p f)⁻¹ * y p f * z p f = (y p f) ^ f := by
  simp [AbelianTwoGenSemidirectPres.z_inv_mul_y_mul_z]

@[ext] theorem hom_ext {G : Type*} [Group G] {p f : ℕ} {φ₁ φ₂ : IiamsG16 p f →* G}
    (hx : φ₁ (x p f) = φ₂ (x p f)) (hy : φ₁ (y p f) = φ₂ (y p f))
    (hz : φ₁ (z p f) = φ₂ (z p f)) : φ₁ = φ₂ :=
  AbelianTwoGenSemidirectPres.hom_ext hx hy hz

/-- Universal homomorphism out of `IiamsG16 p f` induced by `gx, gy, gz : G` satisfying the
defining relations. -/
abbrev lift {G : Type*} [Group G] {p f : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx ^ f) (hconjy : gz⁻¹ * gy * gz = gy ^ f) : IiamsG16 p f →* G :=
  AbelianTwoGenSemidirectPres.lift gx gy gz hx hy hxy hz
    (by simpa using hconjx) (by simpa using hconjy)

@[grind =] theorem lift_x {G : Type*} [Group G] {p f : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx ^ f) (hconjy : gz⁻¹ * gy * gz = gy ^ f) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (x p f) = gx :=
  AbelianTwoGenSemidirectPres.lift_x gx gy gz hx hy hxy hz _ _

@[grind =] theorem lift_y {G : Type*} [Group G] {p f : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx ^ f) (hconjy : gz⁻¹ * gy * gz = gy ^ f) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (y p f) = gy :=
  AbelianTwoGenSemidirectPres.lift_y gx gy gz hx hy hxy hz _ _

@[grind =] theorem lift_z {G : Type*} [Group G] {p f : ℕ} (gx gy gz : G)
    (hx : gx ^ p = 1) (hy : gy ^ p = 1) (hxy : gx * gy = gy * gx) (hz : gz ^ 4 = 1)
    (hconjx : gz⁻¹ * gx * gz = gx ^ f) (hconjy : gz⁻¹ * gy * gz = gy ^ f) :
    lift gx gy gz hx hy hxy hz hconjx hconjy (z p f) = gz :=
  AbelianTwoGenSemidirectPres.lift_z gx gy gz hx hy hxy hz _ _

end IiamsG16

end IiamsGroups

/-! ### Cyclic-base semidirect product model `SemidirectG4` and `iiamsG4MulEquiv` -/

section G4Model

/-- Additive automorphism $a \mapsto f \cdot a$ of `ZMod (p ^ 2)` when $(f^2 + 1) \bmod p^2 = 0$,
with inverse $a \mapsto -f \cdot a$. -/
@[expose] def iiamsG4Aut (p f : ℕ) (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    ZMod (p ^ 2) ≃+ ZMod (p ^ 2) where
  toFun a := (f : ZMod (p ^ 2)) * a
  invFun a := -(f : ZMod (p ^ 2)) * a
  left_inv a := by
    have hsq := zmod_sq_eq_neg_one hf
    calc -(f : ZMod (p ^ 2)) * ((f : ZMod (p ^ 2)) * a)
      _ = -((f : ZMod (p ^ 2)) ^ 2) * a := by ring
      _ = a := by rw [hsq]; ring
  right_inv a := by
    have hsq := zmod_sq_eq_neg_one hf
    calc (f : ZMod (p ^ 2)) * (-(f : ZMod (p ^ 2)) * a)
      _ = -((f : ZMod (p ^ 2)) ^ 2) * a := by ring
      _ = a := by rw [hsq]; ring
  map_add' a b := mul_add _ a b

@[simp, grind =] theorem iiamsG4Aut_apply (p f : ℕ) (hf : (f ^ 2 + 1) % (p ^ 2) = 0)
    (a : ZMod (p ^ 2)) : iiamsG4Aut p f hf a = (f : ZMod (p ^ 2)) * a := rfl

@[simp, grind =] theorem iiamsG4Aut_symm_apply (p f : ℕ) (hf : (f ^ 2 + 1) % (p ^ 2) = 0)
    (a : ZMod (p ^ 2)) : (iiamsG4Aut p f hf).symm a = -(f : ZMod (p ^ 2)) * a := rfl

/-- The fourth iterate of `iiamsG4Aut p f hf` is the identity on `ZMod (p ^ 2)`. -/
theorem iiamsG4Aut_iter_four (p f : ℕ) (hf : (f ^ 2 + 1) % (p ^ 2) = 0) (a : ZMod (p ^ 2)) :
    iiamsG4Aut p f hf (iiamsG4Aut p f hf (iiamsG4Aut p f hf (iiamsG4Aut p f hf a))) = a := by
  have hsq := zmod_sq_eq_neg_one hf
  simp only [iiamsG4Aut_apply]
  calc (f : ZMod (p ^ 2)) * ((f : ZMod (p ^ 2)) * ((f : ZMod (p ^ 2)) *
        ((f : ZMod (p ^ 2)) * a)))
    _ = ((f : ZMod (p ^ 2)) ^ 2) ^ 2 * a := by ring
    _ = a := by rw [hsq]; ring

/-- Concrete cyclic-base semidirect product model
$(\mathbb{Z}/p^2\mathbb{Z}) \rtimes_\varphi (\mathbb{Z}/4\mathbb{Z})$ of $G_4(p, f)$ when
$(f^2 + 1) \bmod p^2 = 0$. -/
abbrev SemidirectG4 (p f : ℕ) (hf : (f ^ 2 + 1) % (p ^ 2) = 0) : Type :=
  Multiplicative (ZMod (p ^ 2)) ⋊[zmodFourAction (iiamsG4Aut p f hf) (iiamsG4Aut_iter_four p f hf)]
    Multiplicative (ZMod 4)

/-- Explicit group isomorphism `IiamsG4 p f ≃* SemidirectG4 p f hf` for $p$ prime and
$(f^2 + 1) \bmod p^2 = 0$, sending $x \mapsto \mathrm{inl}(1)$ and $z \mapsto \mathrm{inr}(1)$. -/
def iiamsG4MulEquiv {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    IiamsG4 p f ≃* SemidirectG4 p f hf :=
  metacyclicMulEquivOfAut (n := 4) (one_lt_pow₀ hp.one_lt (by decide)) (by decide)
    (iiamsG4Aut p f hf) (iiamsG4Aut_iter_four p f hf) (by simp)

@[simp, grind =] theorem iiamsG4MulEquiv_apply_x {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    iiamsG4MulEquiv hp hf (IiamsG4.x p f) = SemidirectProduct.inl (Multiplicative.ofAdd 1) :=
  metacyclicMulEquivOfAut_apply_x (n := 4) (one_lt_pow₀ hp.one_lt (by decide)) (by decide)
    (iiamsG4Aut p f hf) (iiamsG4Aut_iter_four p f hf) (by simp)

@[simp, grind =] theorem iiamsG4MulEquiv_apply_z {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    iiamsG4MulEquiv hp hf (IiamsG4.z p f) = SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
  metacyclicMulEquivOfAut_apply_z (n := 4) (one_lt_pow₀ hp.one_lt (by decide)) (by decide)
    (iiamsG4Aut p f hf) (iiamsG4Aut_iter_four p f hf) (by simp)

@[simp, grind =] theorem iiamsG4MulEquiv_symm_apply {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % (p ^ 2) = 0) (g : SemidirectG4 p f hf) :
    (iiamsG4MulEquiv hp hf).symm g =
      (IiamsG4.x p f) ^ (Multiplicative.toAdd g.left).val *
        (IiamsG4.z p f) ^ (Multiplicative.toAdd g.right).val :=
  metacyclicMulEquivOfAut_symm_apply (n := 4) (one_lt_pow₀ hp.one_lt (by decide)) (by decide)
    (iiamsG4Aut p f hf) (iiamsG4Aut_iter_four p f hf) (by simp) g

end G4Model

end PaperLib.Combinatorics.MenonDifferenceSet
