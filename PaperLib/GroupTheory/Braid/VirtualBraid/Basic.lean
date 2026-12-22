module

public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import PaperLib.GroupTheory.HomotopyBraid.WeldedBraid

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Perm.Coxeter

/-!
# Virtual Braid Groups, Semidirect Splitting, Representations, and the Welded Quotient

This module defines the $n$-strand virtual braid group $VB_n$ (`VirtualBraidGroup n`) by its
standard Bardakov–Bellingeri presentation on classical crossings $\sigma_i$ and virtual crossings
$\rho_i$ (`i : Fin (n - 1)`) subject to the classical braid relations, virtual symmetric relations,
and mixed virtual–classical relations, and develops its core structure:

1. **Presentation, finite presentation, and universal property**:
   `VirtualBraidGen`, `relSet`, `finite_relSet`, `relNormal`, `VirtualBraidGroup`,
   `instIsFinitelyPresented`, `mk`, `sigma`, `rho`, `lift`, `hom_ext`, `gen_induction_on`,
   `closure_range_sigma_union_rho`, all seven defining relation families (plus `mixed_rel_rev`,
   `mixed_rel_symm`, `rho_sigma_rho`, `isConj_sigma`, `isConj_rho`), and `eq_one_of_le_one` /
   `subsingleton_of_le_one` / `subsingleton_zero` / `subsingleton_one`.
2. **Canonical homomorphisms, pure virtual braids, splitting, and shift representation**:
   `ofBraid : TauCeti.BraidGroup n →* VirtualBraidGroup n`,
   `permHom : VirtualBraidGroup n →* Equiv.Perm (Fin n)` with Coxeter section `ofPerm`,
   pure virtual braid subgroup `pureSubgroup n` ($VP_n$) and semidirect product isomorphism
   `semidirectEquiv : VirtualBraidGroup n ≃* pureSubgroup n ⋊ Equiv.Perm (Fin n)`,
   strand inclusion `strandIncl : VirtualBraidGroup (n + 1) →* VirtualBraidGroup (n + 2)`,
   classical exponent sum `sigmaExponentSum : VirtualBraidGroup n →* Multiplicative ℤ`,
   virtual-crossing parity `virtParityHom : VirtualBraidGroup n →* Multiplicative (ZMod 2)`,
   and the virtual-biquandle shift representation
   `shiftRepHom : VirtualBraidGroup n →* Equiv.Perm (Fin n → ℤ)`.
3. **Welded quotient, free-group Artin injectivity, and non-degeneracy**:
   the surjective welded quotient `toWeldedBraidGroup : VirtualBraidGroup n →* WeldedBraidGroup n`
   with kernel `Subgroup.normalClosure (ocRelSet n)` (`ker_toWeldedBraidGroup`) and isomorphism
   `weldedQuotEquiv`, the free-group Artin representation `WeldedBraidGroup.freeArtinRep` proving
   injectivity of `B_n →* WB_n` and `B_n →* VB_n` (`ofBraid_injective`), generator nontriviality,
   orders, non-commutativity (`not_commute_sigma_rho`, `commute_sigma_rho_iff`,
   `exists_not_commute`), pure-subgroup membership criteria, and failure of `(UC)` in `WB_n` and
   `(OC)` in `VB_n` for `n ≥ 3`.

## References

- L. H. Kauffman, *Virtual Knot Theory*, European J. Combin. 20 (1999), 663–691,
  doi:10.1006/eujc.1999.0314.
- V. V. Vershinin, *On homology of virtual braids and Burau representation*,
  J. Knot Theory Ramifications 10 (2001), 795–812, doi:10.1142/s0218216501001165.
- V. G. Bardakov, *The virtual and universal braids*, Fund. Math. 184 (2004), 1–18,
  doi:10.4064/fm184-0-1.
- L. H. Kauffman and S. Lambropoulou, *Virtual braids*, Fund. Math. 184 (2004), 159–186,
  doi:10.4064/fm184-0-11.
- S. Kamada, *Braid presentation of virtual knots and welded knots*, Osaka J. Math. 44 (2007),
  425–438, doi:10.18910/12310.
- V. G. Bardakov and P. Bellingeri, *Combinatorial properties of virtual braids*,
  Topology Appl. 156 (2009), 1071–1082, doi:10.1016/j.topol.2008.10.002.
- R. Fenn, R. Rimányi, and C. Rourke, *The braid-permutation group*, Topology 36 (1997),
  123–135, doi:10.1016/0040-9383(95)00072-0.
- C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics, Springer (2008),
  doi:10.1007/978-0-387-68548-9.
* Paolo Bellingeri, John Guaschi, Stavroula Makri, *Unrestricted virtual braids and
  crystallographic braid groups*, arXiv:2202.13792 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open TauCeti.BraidGroup

namespace Group

/-! ### 1. Presentation, Generators, and Universal Property of `VirtualBraidGroup` -/

/-- Generators of the $n$-strand virtual braid group: classical Artin crossings `sigma i` and
virtual (permutation) crossings `rho i` for `i : Fin (n - 1)`. -/
inductive VirtualBraidGen (n : ℕ) : Type
  | /-- Classical braid crossing generator $\sigma_i$. -/
    sigma (i : Fin (n - 1))
  | /-- Virtual (permutation) crossing generator $\rho_i$. -/
    rho (i : Fin (n - 1))
  deriving DecidableEq

/-- `VirtualBraidGen n` is finite (in bijection with `Fin (n - 1) ⊕ Fin (n - 1)`). -/
instance instFiniteVirtualBraidGen (n : ℕ) : Finite (VirtualBraidGen n) :=
  Finite.of_equiv (Fin (n - 1) ⊕ Fin (n - 1))
    { toFun := Sum.elim .sigma .rho
      invFun := fun | .sigma i => .inl i | .rho i => .inr i
      left_inv := fun | .inl _ => rfl | .inr _ => rfl
      right_inv := fun | .sigma _ => rfl | .rho _ => rfl }

namespace VirtualBraidGroup

section Presentation

/-- Defining relator set of the virtual braid group $VB_n$: classical braid relations (BR1)–(BR2),
virtual symmetric relations (SR1)–(SR3), and mixed relations (MR1)–(MR2). -/
def relSet (n : ℕ) : Set (FreeGroup (VirtualBraidGen n)) :=
  let s : Fin (n - 1) → FreeGroup (VirtualBraidGen n) := fun i ↦ FreeGroup.of (.sigma i)
  let r : Fin (n - 1) → FreeGroup (VirtualBraidGen n) := fun i ↦ FreeGroup.of (.rho i)
  { x | (∃ (i j : Fin (n - 1)), i.val + 1 < j.val ∧ x = s i * s j * (s j * s i)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 = j.val ∧ x = s i * s j * s i * (s j * s i * s j)⁻¹) ∨
        (∃ (i : Fin (n - 1)), x = r i * r i) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 < j.val ∧ x = r i * r j * (r j * r i)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 = j.val ∧ x = r i * r j * r i * (r j * r i * r j)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
          x = s i * r j * (r j * s i)⁻¹) ∨
        (∃ (i j : Fin (n - 1)), i.val + 1 = j.val ∧ x = r i * r j * s i * (s j * r i * r j)⁻¹) }

/-- The defining relator set `relSet n` is finite for every `n`. -/
theorem finite_relSet (n : ℕ) : (relSet n).Finite := by
  let s : Fin (n - 1) → FreeGroup (VirtualBraidGen n) := fun i ↦ FreeGroup.of (.sigma i)
  let r : Fin (n - 1) → FreeGroup (VirtualBraidGen n) := fun i ↦ FreeGroup.of (.rho i)
  let f : Fin 7 × Fin (n - 1) × Fin (n - 1) → FreeGroup (VirtualBraidGen n) := fun ⟨k, i, j⟩ ↦
    match k with
    | 0 => s i * s j * (s j * s i)⁻¹ | 1 => s i * s j * s i * (s j * s i * s j)⁻¹
    | 2 => r i * r i | 3 => r i * r j * (r j * r i)⁻¹
    | 4 => r i * r j * r i * (r j * r i * r j)⁻¹ | 5 => s i * r j * (r j * s i)⁻¹
    | 6 => r i * r j * s i * (s j * r i * r j)⁻¹
  refine (Set.finite_range f).subset ?_
  rintro _ (⟨i, j, -, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, -, rfl⟩ |
    ⟨i, j, -, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨i, j, -, rfl⟩)
  · exact ⟨⟨0, i, j⟩, rfl⟩
  · exact ⟨⟨1, i, j⟩, rfl⟩
  · exact ⟨⟨2, i, i⟩, rfl⟩
  · exact ⟨⟨3, i, j⟩, rfl⟩
  · exact ⟨⟨4, i, j⟩, rfl⟩
  · exact ⟨⟨5, i, j⟩, rfl⟩
  · exact ⟨⟨6, i, j⟩, rfl⟩

/-- Normal closure of `relSet n` in `FreeGroup (VirtualBraidGen n)`. -/
def relNormal (n : ℕ) : Subgroup (FreeGroup (VirtualBraidGen n)) :=
  Subgroup.normalClosure (relSet n)

/-- Definitional formula for `relNormal n`. -/
lemma relNormal_def (n : ℕ) : relNormal n = Subgroup.normalClosure (relSet n) := (rfl)

/-- Normality of `relNormal n` in `FreeGroup (VirtualBraidGen n)`. -/
instance instNormalRelNormal (n : ℕ) : (relNormal n).Normal := Subgroup.normalClosure_normal

end Presentation

end VirtualBraidGroup

/-- The $n$-strand virtual braid group $VB_n$, defined as the quotient of
`FreeGroup (VirtualBraidGen n)` by `VirtualBraidGroup.relNormal n`. -/
abbrev VirtualBraidGroup (n : ℕ) : Type :=
  FreeGroup (VirtualBraidGen n) ⧸ VirtualBraidGroup.relNormal n

namespace VirtualBraidGroup

/-- Every virtual braid group `VirtualBraidGroup n` is finitely presented. -/
instance instIsFinitelyPresented (n : ℕ) :
    _root_.Group.IsFinitelyPresented (VirtualBraidGroup n) :=
  _root_.Group.IsFinitelyPresented.quotient (relNormal n) ⟨relSet n, finite_relSet n, rfl⟩

section Basic

/-- Canonical quotient homomorphism `FreeGroup (VirtualBraidGen n) →* VirtualBraidGroup n`. -/
def mk (n : ℕ) : FreeGroup (VirtualBraidGen n) →* VirtualBraidGroup n :=
  QuotientGroup.mk' (relNormal n)

/-- Definitional formula for `mk n`. -/
lemma mk_def (n : ℕ) : mk n = QuotientGroup.mk' (relNormal n) := (rfl)

/-- The quotient projection `mk n` is surjective. -/
theorem mk_surjective (n : ℕ) : Function.Surjective (mk n) :=
  QuotientGroup.mk'_surjective (relNormal n)

/-- An element of `FreeGroup (VirtualBraidGen n)` vanishes in `VirtualBraidGroup n` iff it lies
in `relNormal n`. -/
theorem mk_eq_one_iff {n : ℕ} {x : FreeGroup (VirtualBraidGen n)} :
    mk n x = 1 ↔ x ∈ relNormal n := QuotientGroup.eq_one_iff x

/-- Quotient induction principle for `VirtualBraidGroup n` via `mk n`. -/
@[induction_eliminator]
theorem induction_on {n : ℕ} {P : VirtualBraidGroup n → Prop} (w : VirtualBraidGroup n)
    (h : ∀ x : FreeGroup (VirtualBraidGen n), P (mk n x)) : P w := Quotient.inductionOn w h

/-- The `i`-th classical braid generator $\sigma_i \in VB_n$. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : VirtualBraidGroup n := mk n (FreeGroup.of (.sigma i))

/-- Definitional formula for `sigma i`. -/
lemma sigma_def {n : ℕ} (i : Fin (n - 1)) : sigma i = mk n (FreeGroup.of (.sigma i)) := (rfl)

/-- The `i`-th virtual (permutation) crossing generator $\rho_i \in VB_n$. -/
def rho {n : ℕ} (i : Fin (n - 1)) : VirtualBraidGroup n := mk n (FreeGroup.of (.rho i))

/-- Definitional formula for `rho i`. -/
lemma rho_def {n : ℕ} (i : Fin (n - 1)) : rho i = mk n (FreeGroup.of (.rho i)) := (rfl)

/-- Generator induction principle for `VirtualBraidGroup n`. -/
theorem gen_induction_on {n : ℕ} {P : VirtualBraidGroup n → Prop} (w : VirtualBraidGroup n)
    (one : P 1) (sigma : ∀ i : Fin (n - 1), P (VirtualBraidGroup.sigma i))
    (rho : ∀ i : Fin (n - 1), P (VirtualBraidGroup.rho i))
    (mul : ∀ a b : VirtualBraidGroup n, P a → P b → P (a * b))
    (inv : ∀ a : VirtualBraidGroup n, P a → P a⁻¹) : P w := by
  induction w with | h x =>
  induction x using FreeGroup.induction_on with
  | one => simpa only [map_one] using one
  | of g => cases g with | sigma i => exact sigma i | rho i => exact rho i
  | inv_of g =>
    rw [map_inv]; cases g with | sigma i => exact inv _ (sigma i) | rho i => exact inv _ (rho i)
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb

/-- Universal property of `VirtualBraidGroup n`: families `fs fr : Fin (n - 1) → G` satisfying the
classical braid, virtual symmetric, and mixed relations induce a unique group homomorphism
`VirtualBraidGroup n →* G`. -/
def lift {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (hss_comm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val → fs i * fs j = fs j * fs i)
    (hss_braid : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fs i * fs j * fs i = fs j * fs i * fs j)
    (hrr_self : ∀ i : Fin (n - 1), fr i * fr i = 1)
    (hrr_comm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val → fr i * fr j = fr j * fr i)
    (hrr_braid : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fr i * fr j * fr i = fr j * fr i * fr j)
    (hsr_comm : ∀ {i j : Fin (n - 1)}, i.val + 1 < j.val ∨ j.val + 1 < i.val →
        fs i * fr j = fr j * fs i)
    (hmixed : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val → fr i * fr j * fs i = fs j * fr i * fr j) :
    VirtualBraidGroup n →* G :=
  let φ : FreeGroup (VirtualBraidGen n) →* G :=
    FreeGroup.lift fun g ↦ match g with | .sigma i => fs i | .rho i => fr i
  QuotientGroup.lift (relNormal n) φ fun x hx ↦ by
    have hle : relNormal n ≤ φ.ker := by
      rw [relNormal_def]; refine Subgroup.normalClosure_le_normal fun y hy ↦ ?_
      rw [SetLike.mem_coe, MonoidHom.mem_ker]
      rcases hy with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ |
        ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ <;>
        simp only [φ, map_mul, map_inv, FreeGroup.lift_apply_of]
      · exact mul_inv_eq_one.mpr (hss_comm hij)
      · exact mul_inv_eq_one.mpr (hss_braid hij)
      · exact hrr_self i
      · exact mul_inv_eq_one.mpr (hrr_comm hij)
      · exact mul_inv_eq_one.mpr (hrr_braid hij)
      · exact mul_inv_eq_one.mpr (hsr_comm hij)
      · exact mul_inv_eq_one.mpr (hmixed hij)
    exact hle hx

/-- Evaluating `lift` on a quotient class `mk n x`. -/
@[simp] theorem lift_mk {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7) (x : FreeGroup (VirtualBraidGen n)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 (mk n x) =
      FreeGroup.lift (fun g ↦ match g with | .sigma i => fs i | .rho i => fr i) x := (rfl)

/-- Evaluating `lift` on a classical generator `sigma i` gives `fs i`. -/
@[simp, grind =] theorem lift_sigma {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7) (i : Fin (n - 1)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 (sigma i) = fs i := by
  rw [sigma_def, lift_mk, FreeGroup.lift_apply_of]

/-- Evaluating `lift` on a virtual generator `rho i` gives `fr i`. -/
@[simp, grind =] theorem lift_rho {n : ℕ} {G : Type*} [Group G] (fs fr : Fin (n - 1) → G)
    (h1 h2 h3 h4 h5 h6 h7) (i : Fin (n - 1)) :
    lift fs fr h1 h2 h3 h4 h5 h6 h7 (rho i) = fr i := by
  rw [rho_def, lift_mk, FreeGroup.lift_apply_of]

/-- Two group homomorphisms out of `VirtualBraidGroup n` agree if they agree on all `sigma i` and
all `rho i`. -/
@[ext] theorem hom_ext {n : ℕ} {G : Type*} [Group G] {φ ψ : VirtualBraidGroup n →* G}
    (hs : ∀ i : Fin (n - 1), φ (sigma i) = ψ (sigma i))
    (hr : ∀ i : Fin (n - 1), φ (rho i) = ψ (rho i)) : φ = ψ := by
  apply MonoidHom.ext; intro w; induction w using gen_induction_on with
  | one => rw [map_one, map_one] | sigma i => exact hs i | rho i => exact hr i
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb] | inv a ha => rw [map_inv, map_inv, ha]

private lemma eq_of_mul_inv_mem_relSet {n : ℕ} {a b : FreeGroup (VirtualBraidGen n)}
    (h : a * b⁻¹ ∈ relSet n) : mk n a = mk n b := by
  apply eq_of_mul_inv_eq_one; rw [← map_inv, ← map_mul, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure h

/-- Distant classical crossings commute in `VirtualBraidGroup n`. -/
theorem sigma_mul_sigma_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * sigma j = sigma j * sigma i :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (Or.inl ⟨i, j, by omega, rfl⟩))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (Or.inl ⟨j, i, by omega, rfl⟩)).symm)

/-- Adjacent classical crossings satisfy the braid relation in `VirtualBraidGroup n`. -/
theorem sigma_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j :=
  h.elim (fun hij ↦ eq_of_mul_inv_mem_relSet (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet (Or.inr (Or.inl ⟨j, i, hji, rfl⟩))).symm)

/-- Every virtual generator `rho i` is an involution (`rho i * rho i = 1`). -/
@[simp, grind =] theorem rho_mul_self {n : ℕ} (i : Fin (n - 1)) : rho i * rho i = 1 := by
  rw [rho_def, ← map_mul, mk_eq_one_iff, relNormal_def]
  exact Subgroup.subset_normalClosure (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))

/-- The inverse of a virtual generator `rho i` is `rho i`. -/
@[simp, grind =] theorem rho_inv {n : ℕ} (i : Fin (n - 1)) : (rho i)⁻¹ = rho i :=
  inv_eq_of_mul_eq_one_right (rho_mul_self i)

/-- Every elementary virtual crossing squares to `1`. -/
@[simp] theorem rho_sq {n : ℕ} (i : Fin (n - 1)) : rho i ^ 2 = 1 := by
  rw [sq, rho_mul_self]

/-- Right multiplication by `rho i` is an involution. -/
@[simp] theorem mul_rho_mul_self {n : ℕ} (b : VirtualBraidGroup n) (i : Fin (n - 1)) :
    b * rho i * rho i = b := by
  rw [mul_assoc, rho_mul_self, mul_one]

/-- Distant virtual crossings commute in `VirtualBraidGroup n`. -/
theorem rho_mul_rho_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : rho i * rho j = rho j * rho i :=
  h.elim
    (fun hij ↦ eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, by omega, rfl⟩)))))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, by omega, rfl⟩))))).symm)

/-- Adjacent virtual crossings satisfy the braid relation in `VirtualBraidGroup n`. -/
theorem rho_braid {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    rho i * rho j * rho i = rho j * rho i * rho j :=
  h.elim
    (fun hij ↦ eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))))))
    (fun hji ↦ (eq_of_mul_inv_mem_relSet
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, i, hji, rfl⟩)))))).symm)

/-- Distant classical and virtual crossings commute in `VirtualBraidGroup n`. -/
theorem sigma_mul_rho_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) : sigma i * rho j = rho j * sigma i :=
  eq_of_mul_inv_mem_relSet
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, by omega, rfl⟩))))))

/-- Mixed relation $\rho_i \rho_j \sigma_i = \sigma_j \rho_i \rho_j$ for `i.1 + 1 = j.1`. -/
theorem mixed_rel {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rho i * rho j * sigma i = sigma j * rho i * rho j :=
  eq_of_mul_inv_mem_relSet
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, h, rfl⟩))))))

/-- Reversed mixed relation $\rho_j \rho_i \sigma_j = \sigma_i \rho_j \rho_i$ for
`i.1 + 1 = j.1`. -/
theorem mixed_rel_rev {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rho j * rho i * sigma j = sigma i * rho j * rho i := by
  calc rho j * rho i * sigma j
      = rho j * rho i * (sigma j * rho i * rho j) * rho j * rho i := by
        simp only [mul_assoc, rho_mul_self, mul_one]
    _ = rho j * rho i * (rho i * rho j * sigma i) * rho j * rho i := by rw [mixed_rel h]
    _ = sigma i * rho j * rho i := by
        simp only [mul_assoc, ← mul_assoc (rho i) (rho i), rho_mul_self, one_mul,
          ← mul_assoc (rho j) (rho j)]

/-- Symmetric mixed relation $\rho_i \rho_j \sigma_i = \sigma_j \rho_i \rho_j$ whenever `i` and `j`
are adjacent (`i.1 + 1 = j.1 ∨ j.1 + 1 = i.1`). -/
theorem mixed_rel_symm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    rho i * rho j * sigma i = sigma j * rho i * rho j :=
  h.elim mixed_rel mixed_rel_rev

/-- Conjugating `σ_i` by `ρ_j` equals conjugating `σ_j` by `ρ_i` whenever `i.1 + 1 = j.1`. -/
theorem rho_sigma_rho {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    rho j * sigma i * rho j = rho i * sigma j * rho i := by
  calc rho j * sigma i * rho j
      = rho i * (rho i * rho j * sigma i) * rho j := by
        simp only [mul_assoc, ← mul_assoc (rho i) (rho i), rho_mul_self, one_mul]
    _ = rho i * (sigma j * rho i * rho j) * rho j := by rw [mixed_rel h]
    _ = rho i * sigma j * rho i := by simp only [mul_assoc, rho_mul_self, mul_one]

/-- All classical elementary crossings `sigma i` are conjugate in `VirtualBraidGroup n`. -/
theorem isConj_sigma {n : ℕ} (i j : Fin (n - 1)) : IsConj (sigma i) (sigma j) := by
  have h0 : ∀ k : Fin (n - 1), IsConj (sigma (n := n) ⟨0, by have := i.isLt; omega⟩) (sigma k) := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => exact IsConj.refl _
    | succ k ih =>
      refine (ih (by omega)).trans (isConj_iff.mpr ⟨sigma ⟨k, by omega⟩ * sigma ⟨k + 1, hk⟩, ?_⟩)
      rw [sigma_braid (n := n) (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) (Or.inl rfl)]; group
  exact (h0 i).symm.trans (h0 j)

/-- All virtual elementary crossings `rho i` are conjugate in `VirtualBraidGroup n`. -/
theorem isConj_rho {n : ℕ} (i j : Fin (n - 1)) : IsConj (rho i) (rho j) := by
  have h0 : ∀ k : Fin (n - 1), IsConj (rho (n := n) ⟨0, by have := i.isLt; omega⟩) (rho k) := by
    rintro ⟨k, hk⟩
    induction k with
    | zero => exact IsConj.refl _
    | succ k ih =>
      refine (ih (by omega)).trans (isConj_iff.mpr ⟨rho ⟨k, by omega⟩ * rho ⟨k + 1, hk⟩, ?_⟩)
      rw [rho_braid (n := n) (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) (Or.inl rfl)]; group
  exact (h0 i).symm.trans (h0 j)

/-- The classical and virtual crossing generators generate `VirtualBraidGroup n`. -/
@[simp] theorem closure_range_sigma_union_rho {n : ℕ} :
    Subgroup.closure (Set.range (sigma (n := n)) ∪ Set.range (rho (n := n))) = ⊤ := by
  rw [eq_top_iff]; rintro w -
  induction w using gen_induction_on with
  | one => exact one_mem _
  | sigma i => exact Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)
  | rho i => exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
  | mul _ _ ha hb => exact mul_mem ha hb
  | inv _ ha => exact inv_mem ha

/-- On at most one strand there are no generators, so every virtual braid is trivial. -/
theorem eq_one_of_le_one {n : ℕ} (hn : n ≤ 1) (b : VirtualBraidGroup n) : b = 1 := by
  induction b using gen_induction_on with
  | one => rfl | sigma i => exact absurd i.isLt (by omega) | rho i => exact absurd i.isLt (by omega)
  | mul _ _ hx hy => rw [hx, hy, mul_one] | inv _ hx => rw [hx, inv_one]

/-- For `n ≤ 1`, `VirtualBraidGroup n` is a subsingleton. -/
theorem subsingleton_of_le_one {n : ℕ} (hn : n ≤ 1) : Subsingleton (VirtualBraidGroup n) :=
  ⟨fun a b ↦ (eq_one_of_le_one hn a).trans (eq_one_of_le_one hn b).symm⟩

/-- On zero strands, `VirtualBraidGroup 0` is a subsingleton. -/
theorem subsingleton_zero : Subsingleton (VirtualBraidGroup 0) := subsingleton_of_le_one (by omega)

/-- On one strand, `VirtualBraidGroup 1` is a subsingleton. -/
theorem subsingleton_one : Subsingleton (VirtualBraidGroup 1) := subsingleton_of_le_one (by omega)

end Basic

/-! ### 2. Canonical Homomorphisms, Pure Virtual Subgroup, and Semidirect Splitting -/

section Homomorphisms

/-- Canonical homomorphism `TauCeti.BraidGroup n →* VirtualBraidGroup n` sending
`TauCeti.BraidGroup.sigma i ↦ VirtualBraidGroup.sigma i`. -/
def ofBraid (n : ℕ) : TauCeti.BraidGroup n →* VirtualBraidGroup n :=
  TauCeti.BraidGroup.lift sigma (fun h ↦ sigma_mul_sigma_comm h) (fun h ↦ sigma_braid h)

/-- Evaluating `ofBraid n` on `TauCeti.BraidGroup.sigma i` gives `sigma i`. -/
@[simp, grind =] theorem ofBraid_sigma {n : ℕ} (i : Fin (n - 1)) :
    ofBraid n (TauCeti.BraidGroup.sigma i) = sigma i := by
  rw [ofBraid, TauCeti.BraidGroup.lift_sigma]

/-- Strand-permutation homomorphism `VirtualBraidGroup n →* Equiv.Perm (Fin n)` sending both
`sigma i` and `rho i` to `transposition i`. -/
def permHom (n : ℕ) : VirtualBraidGroup n →* Equiv.Perm (Fin n) :=
  lift transposition transposition
    (fun h ↦ transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun h ↦ transposition_braid (Or.inl h)) transposition_mul_self
    (fun h ↦ transposition_mul_transposition_comm (Or.inl (by omega)))
    (fun h ↦ transposition_braid (Or.inl h))
    (fun h ↦ transposition_mul_transposition_comm (by omega))
    (fun h ↦ transposition_braid (Or.inl h))

/-- Evaluating `permHom n` on `sigma i` gives `transposition i`. -/
@[simp, grind =] theorem permHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    permHom n (sigma i) = transposition i := by rw [permHom, lift_sigma]

/-- Evaluating `permHom n` on `rho i` gives `transposition i`. -/
@[simp, grind =] theorem permHom_rho {n : ℕ} (i : Fin (n - 1)) :
    permHom n (rho i) = transposition i := by rw [permHom, lift_rho]

/-- `permHom n` restricts along `ofBraid n` to the classical braid permutation homomorphism. -/
@[simp] theorem permHom_ofBraid (n : ℕ) :
    (permHom n).comp (ofBraid n) = TauCeti.BraidGroup.permHom n :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofBraid_sigma, permHom_sigma, TauCeti.BraidGroup.permHom_sigma]

private lemma isLiftable_rho (n : ℕ) : (CoxeterMatrix.A (n - 1)).IsLiftable (rho (n := n)) := by
  intro i j; rcases eq_or_ne i j with rfl | hij; · simp
  have hv : (i : ℕ) ≠ j := fun hv ↦ hij (Fin.ext hv)
  by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · rw [TauCeti.coxeterMatrixA_eq_three hadj]
    calc (rho i * rho j) ^ 3
        = (rho i * rho j * rho i) * (rho j * rho i * rho j) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (rho i * rho j * rho i) * (rho i * rho j * rho i) := by rw [rho_braid hadj]
      _ = 1 := by simp only [mul_assoc, ← mul_assoc (rho i) (rho i), rho_mul_self, one_mul,
          ← mul_assoc (rho j) (rho j)]
  · have h2 : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
    rw [TauCeti.coxeterMatrixA_eq_two h2, pow_two, mul_assoc, ← mul_assoc (rho j),
      ← rho_mul_rho_comm h2, mul_assoc, rho_mul_self, mul_one, rho_mul_self]

/-- Canonical section `Equiv.Perm (Fin n) →* VirtualBraidGroup n` sending
`transposition i ↦ rho i`. -/
noncomputable def ofPerm (n : ℕ) : Equiv.Perm (Fin n) →* VirtualBraidGroup n :=
  (TauCeti.permCoxeterSystem n).lift ⟨rho, isLiftable_rho n⟩

/-- Evaluating `ofPerm n` on `transposition i` gives `rho i`. -/
@[simp, grind =] theorem ofPerm_transposition {n : ℕ} (i : Fin (n - 1)) :
    ofPerm n (transposition i) = rho i := by
  rw [ofPerm, ← TauCeti.permCoxeterSystem_simple i]
  exact CoxeterSystem.lift_apply_simple (TauCeti.permCoxeterSystem n) (isLiftable_rho n) i

/-- `ofPerm n` is a right inverse to `permHom n` as a group homomorphism. -/
@[simp] theorem permHom_comp_ofPerm (n : ℕ) :
    (permHom n).comp (ofPerm n) = MonoidHom.id (Equiv.Perm (Fin n)) :=
  (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, MonoidHom.id_apply, TauCeti.permCoxeterSystem_simple,
      ofPerm_transposition, permHom_rho]

/-- Evaluating `permHom n (ofPerm n π)` returns `π`. -/
@[simp, grind =] theorem permHom_ofPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permHom n (ofPerm n π) = π := DFunLike.congr_fun (permHom_comp_ofPerm n) π

/-- The virtual symmetric embedding `ofPerm n` is injective. -/
theorem ofPerm_injective (n : ℕ) : Function.Injective (ofPerm n) :=
  Function.LeftInverse.injective (permHom_ofPerm (n := n))

/-- The strand-permutation homomorphism `permHom n` is surjective. -/
theorem permHom_surjective (n : ℕ) : Function.Surjective (permHom n) :=
  Function.RightInverse.surjective (permHom_ofPerm (n := n))

/-- The pure virtual braid subgroup $VP_n = \ker(\pi_{VP}) \trianglelefteq VB_n$. -/
def pureSubgroup (n : ℕ) : Subgroup (VirtualBraidGroup n) := (permHom n).ker

/-- Definitional formula for `pureSubgroup n`. -/
lemma pureSubgroup_def (n : ℕ) : pureSubgroup n = (permHom n).ker := (rfl)

/-- `pureSubgroup n` is normal in `VirtualBraidGroup n`. -/
instance instNormalPureSubgroup (n : ℕ) : (pureSubgroup n).Normal :=
  (permHom n).normal_ker

/-- Membership in `pureSubgroup n` is triviality of the induced strand permutation. -/
@[simp, grind =] theorem mem_pureSubgroup_iff {n : ℕ} {w : VirtualBraidGroup n} :
    w ∈ pureSubgroup n ↔ permHom n w = 1 := MonoidHom.mem_ker

/-- Conjugation action of `Equiv.Perm (Fin n)` on `pureSubgroup n` via `ofPerm n`. -/
noncomputable def permConjAct (n : ℕ) :
    Equiv.Perm (Fin n) →* MulAut (pureSubgroup n) where
  toFun π :=
    { toFun := fun p ↦ ⟨ofPerm n π * p.val * (ofPerm n π)⁻¹,
        (instNormalPureSubgroup n).conj_mem p.val p.property (ofPerm n π)⟩
      invFun := fun p ↦ ⟨(ofPerm n π)⁻¹ * p.val * ofPerm n π, by
        simpa only [inv_inv] using (instNormalPureSubgroup n).conj_mem p.val p.property
            (ofPerm n π)⁻¹⟩
      left_inv := fun p ↦ Subtype.ext (by group)
      right_inv := fun p ↦ Subtype.ext (by group)
      map_mul' := fun p q ↦ Subtype.ext (by simp [mul_assoc]) }
  map_one' := MulEquiv.toMonoidHom_injective <| MonoidHom.ext fun p ↦ Subtype.ext (by simp)
  map_mul' := fun π₁ π₂ ↦ MulEquiv.toMonoidHom_injective <| MonoidHom.ext fun p ↦
    Subtype.ext <| by
      change ofPerm n (π₁ * π₂) * p.val * (ofPerm n (π₁ * π₂))⁻¹ =
        ofPerm n π₁ * (ofPerm n π₂ * p.val * (ofPerm n π₂)⁻¹) * (ofPerm n π₁)⁻¹
      simp only [map_mul, mul_inv_rev]; group

/-- Evaluation of `permConjAct n` coerced to `VirtualBraidGroup n`. -/
@[simp, grind =] theorem coe_permConjAct_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (p : pureSubgroup n) :
    (permConjAct n π p : VirtualBraidGroup n) = ofPerm n π * p.val * (ofPerm n π)⁻¹ := (rfl)

/-- Canonical semidirect product isomorphism
`VirtualBraidGroup n ≃* pureSubgroup n ⋊[permConjAct n] Equiv.Perm (Fin n)`. -/
noncomputable def semidirectEquiv (n : ℕ) :
    VirtualBraidGroup n ≃* pureSubgroup n ⋊[permConjAct n] Equiv.Perm (Fin n) where
  toFun w := ⟨⟨w * (ofPerm n (permHom n w))⁻¹, by simp⟩, permHom n w⟩
  invFun x := x.left.val * ofPerm n x.right
  left_inv w := by simp
  right_inv x := by
    ext
    · have hp : permHom n (x.left.val * ofPerm n x.right) = x.right := by
        simp [mem_pureSubgroup_iff.mp x.left.property]
      simp [hp]
    · simp [mem_pureSubgroup_iff.mp x.left.property]
  map_mul' a b := by
    ext
    · simp only [map_mul, mul_inv_rev, SemidirectProduct.mul_left, Subgroup.coe_mul,
        coe_permConjAct_apply]
      group
    · simp

/-- Forward evaluation of `semidirectEquiv n`. -/
@[simp, grind =] theorem semidirectEquiv_apply {n : ℕ} (w : VirtualBraidGroup n) :
    semidirectEquiv n w = ⟨⟨w * (ofPerm n (permHom n w))⁻¹, by simp⟩, permHom n w⟩ :=
  SemidirectProduct.ext (Subtype.ext (rfl)) (rfl)

/-- Inverse evaluation of `semidirectEquiv n`. -/
@[simp, grind =] theorem semidirectEquiv_symm_apply {n : ℕ}
    (x : pureSubgroup n ⋊[permConjAct n] Equiv.Perm (Fin n)) :
    (semidirectEquiv n).symm x = x.left.val * ofPerm n x.right := (rfl)

/-- Classical crossing exponent-sum homomorphism `VirtualBraidGroup n →* Multiplicative ℤ`,
sending `sigma i ↦ Multiplicative.ofAdd 1` and `rho i ↦ 1`. -/
def sigmaExponentSum (n : ℕ) : VirtualBraidGroup n →* Multiplicative ℤ :=
  lift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ)) (fun _ ↦ 1)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ ↦ one_mul 1)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun _ ↦ by rw [mul_one, one_mul])
    (fun _ ↦ by simp only [one_mul, mul_one])

/-- Evaluating `sigmaExponentSum n` on `sigma i` gives `Multiplicative.ofAdd 1`. -/
@[simp, grind =] theorem sigmaExponentSum_sigma {n : ℕ} (i : Fin (n - 1)) :
    sigmaExponentSum n (sigma i) = Multiplicative.ofAdd 1 := by
  rw [sigmaExponentSum, lift_sigma]

/-- Evaluating `sigmaExponentSum n` on `rho i` gives `1`. -/
@[simp, grind =] theorem sigmaExponentSum_rho {n : ℕ} (i : Fin (n - 1)) :
    sigmaExponentSum n (rho i) = 1 := by
  rw [sigmaExponentSum, lift_rho]

/-- `sigmaExponentSum n` restricts along `ofBraid n` to the classical braid exponent sum. -/
@[simp] theorem sigmaExponentSum_comp_ofBraid (n : ℕ) :
    (sigmaExponentSum n).comp (ofBraid n) =
      TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofBraid_sigma, sigmaExponentSum_sigma,
      TauCeti.BraidGroup.exponentSum_sigma]

/-- The strand-inclusion homomorphism `VirtualBraidGroup (n + 1) →* VirtualBraidGroup (n + 2)`
adding one uncrossed strand at the top. -/
def strandIncl {n : ℕ} : VirtualBraidGroup (n + 1) →* VirtualBraidGroup (n + 2) :=
  lift (n := n + 1) (fun i : Fin n ↦ sigma i.castSucc) (fun i : Fin n ↦ rho i.castSucc)
    (fun h ↦ sigma_mul_sigma_comm (Or.inl (by simp; omega)))
    (fun h ↦ sigma_braid (Or.inl (by simpa using h)))
    (fun i ↦ rho_mul_self (n := n + 2) i.castSucc)
    (fun h ↦ rho_mul_rho_comm (Or.inl (by simp; omega)))
    (fun h ↦ rho_braid (Or.inl (by simpa using h)))
    (fun h ↦ sigma_mul_rho_comm (by simp; omega))
    (fun h ↦ mixed_rel (by simpa using h))

/-- `strandIncl` preserves classical generator indices under `Fin.castSucc`. -/
@[simp, grind =] theorem strandIncl_sigma {n : ℕ} (i : Fin n) :
    strandIncl (sigma i) = sigma i.castSucc := by rw [strandIncl, lift_sigma]

/-- `strandIncl` preserves virtual generator indices under `Fin.castSucc`. -/
@[simp, grind =] theorem strandIncl_rho {n : ℕ} (i : Fin n) :
    strandIncl (rho i) = rho i.castSucc := by rw [strandIncl, lift_rho]

/-- Strand inclusion intertwines `ofBraid` with `TauCeti.BraidGroup.strandIncl`. -/
@[simp] theorem strandIncl_ofBraid {n : ℕ} (b : TauCeti.BraidGroup (n + 1)) :
    strandIncl (ofBraid (n + 1) b) = ofBraid (n + 2) (TauCeti.BraidGroup.strandIncl b) := by
  have h : strandIncl.comp (ofBraid (n + 1)) =
      (ofBraid (n + 2)).comp (TauCeti.BraidGroup.strandIncl (n := n)) :=
    TauCeti.BraidGroup.hom_ext fun i ↦ by simp
  exact DFunLike.congr_fun h b

/-- On the existing `n + 1` strands, `strandIncl b` induces the same permutation as `b`. -/
@[simp] theorem permHom_strandIncl_castSucc {n : ℕ} (b : VirtualBraidGroup (n + 1))
    (i : Fin (n + 1)) :
    permHom (n + 2) (strandIncl b) i.castSucc = (permHom (n + 1) b i).castSucc := by
  have hswap : ∀ (k : Fin n) (j : Fin (n + 1)),
      transposition (n := n + 2) k.castSucc j.castSucc =
        (transposition (n := n + 1) k j).castSucc := fun k j ↦ by
    rw [transposition_eq_swap_castSucc_succ, transposition_eq_swap_castSucc_succ, Fin.succ_castSucc]
    exact ((Fin.castSucc_injective (n + 1)).map_swap _ _ _).symm
  revert i; induction b using gen_induction_on with
  | one => simp | sigma k => intro i; simp [hswap] | rho k => intro i; simp [hswap]
  | mul a b ha hb => intro i; simp [Equiv.Perm.mul_apply, hb i, ha]
  | inv a ha =>
    intro i; rw [map_inv, map_inv]; refine (permHom (n + 2) (strandIncl a)).injective ?_
    rw [map_inv, ha ((permHom (n + 1) a)⁻¹ i)]; simp

/-- The new top strand added by `strandIncl` is fixed by the strand permutation. -/
@[simp] theorem permHom_strandIncl_last {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
    permHom (n + 2) (strandIncl b) (Fin.last (n + 1)) = Fin.last (n + 1) := by
  have hswap : ∀ k : Fin n, transposition (n := n + 2) k.castSucc (Fin.last (n + 1)) =
      Fin.last (n + 1) := fun k ↦ by
    rw [transposition_eq_swap_castSucc_succ, Fin.succ_castSucc]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm
  induction b using gen_induction_on with
  | one => simp | sigma k => simp [hswap] | rho k => simp [hswap]
  | mul a b ha hb => rw [map_mul, map_mul, Equiv.Perm.mul_apply, hb, ha]
  | inv a ha =>
    rw [map_inv, map_inv]; refine (permHom (n + 2) (strandIncl a)).injective ?_; rw [ha]; simp

/-- The last classical generator `sigma (Fin.last n)` transposes the top two strands. -/
theorem permHom_sigma_last (n : ℕ) :
    permHom (n + 2) (sigma (Fin.last n)) =
      Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1)) := by
  rw [permHom_sigma, transposition_eq_swap_castSucc_succ, Fin.succ_last]

/-- The last virtual generator `rho (Fin.last n)` transposes the top two strands. -/
theorem permHom_rho_last (n : ℕ) :
    permHom (n + 2) (rho (Fin.last n)) =
      Equiv.swap (Fin.castSucc (Fin.last n)) (Fin.last (n + 1)) := by
  rw [permHom_rho, transposition_eq_swap_castSucc_succ, Fin.succ_last]

/-- Adding an uncrossed strand preserves the classical exponent sum of a virtual braid. -/
theorem sigmaExponentSum_strandIncl {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
    sigmaExponentSum (n + 2) (strandIncl b) = sigmaExponentSum (n + 1) b :=
  DFunLike.congr_fun (hom_ext (φ := (sigmaExponentSum (n + 2)).comp strandIncl)
    (ψ := sigmaExponentSum (n + 1)) (fun _ ↦ by simp) (fun _ ↦ by simp)) b

/-- Virtual-crossing parity homomorphism `VirtualBraidGroup n →* Multiplicative (ZMod 2)`,
sending `sigma i ↦ 1` and `rho i ↦ Multiplicative.ofAdd 1`. -/
def virtParityHom (n : ℕ) : VirtualBraidGroup n →* Multiplicative (ZMod 2) :=
  lift (fun _ ↦ 1) (fun _ ↦ Multiplicative.ofAdd 1) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by rw [← ofAdd_add]; rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ by rw [one_mul, mul_one]) (fun _ ↦ by rw [mul_one, one_mul])

/-- Evaluating `virtParityHom n` on `sigma i` gives `1`. -/
@[simp, grind =] theorem virtParityHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    virtParityHom n (sigma i) = 1 := by rw [virtParityHom, lift_sigma]

/-- Evaluating `virtParityHom n` on `rho i` gives `Multiplicative.ofAdd 1`. -/
@[simp, grind =] theorem virtParityHom_rho {n : ℕ} (i : Fin (n - 1)) :
    virtParityHom n (rho i) = Multiplicative.ofAdd 1 := by rw [virtParityHom, lift_rho]

/-- Every embedded classical braid has virtual parity `0` (`1` in `Multiplicative (ZMod 2)`). -/
@[simp] theorem virtParityHom_ofBraid {n : ℕ} (b : TauCeti.BraidGroup n) :
    virtParityHom n (ofBraid n b) = 1 :=
  DFunLike.congr_fun (TauCeti.BraidGroup.hom_ext (f := (virtParityHom n).comp (ofBraid n))
    (g := 1) fun _ ↦ by simp) b

/-- Adding an uncrossed strand preserves the virtual parity of a virtual braid. -/
theorem virtParityHom_strandIncl {n : ℕ} (b : VirtualBraidGroup (n + 1)) :
    virtParityHom (n + 2) (strandIncl b) = virtParityHom (n + 1) b :=
  DFunLike.congr_fun (hom_ext (φ := (virtParityHom (n + 2)).comp strandIncl)
    (ψ := virtParityHom (n + 1)) (fun _ ↦ by simp) (fun _ ↦ by simp)) b

private def shiftRhoFun {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) (k : Fin n) : ℤ :=
  if k = strand i then x (strandSucc i) - 1
  else if k = strandSucc i then x (strand i) + 1 else x k

private lemma shiftRhoFun_involutive {n : ℕ} (i : Fin (n - 1)) :
    Function.Involutive (shiftRhoFun i) := fun x ↦ funext fun k ↦ by
  have hne := strand_ne_strandSucc i
  rcases eq_or_ne k (strand i) with rfl | h1
  · simp [shiftRhoFun, hne.symm]
  · rcases eq_or_ne k (strandSucc i) with rfl | h2
    · simp [shiftRhoFun, h1]
    · simp [shiftRhoFun, h1, h2]

/-- Permutation of `Fin n → ℤ` induced by a classical generator `σ_i`, swapping coordinates
`i` and `i + 1`. -/
def shiftSigma {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n → ℤ) where
  toFun x k := x (transposition i k)
  invFun x k := x (transposition i k)
  left_inv x := funext fun k ↦ by
    simp only [← Equiv.Perm.mul_apply, transposition_mul_self, Equiv.Perm.one_apply]
  right_inv x := funext fun k ↦ by
    simp only [← Equiv.Perm.mul_apply, transposition_mul_self, Equiv.Perm.one_apply]

/-- Defining equation for `shiftSigma`. -/
theorem shiftSigma_def {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) (k : Fin n) :
    shiftSigma i x k = x (transposition i k) := (rfl)

/-- `shiftSigma` maps coordinate `strand i` to `x (strandSucc i)`. -/
@[simp] theorem shiftSigma_strand {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) :
    shiftSigma i x (strand i) = x (strandSucc i) := by
  rw [shiftSigma_def, transposition_apply_strand]

/-- `shiftSigma` maps coordinate `strandSucc i` to `x (strand i)`. -/
@[simp] theorem shiftSigma_strandSucc {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) :
    shiftSigma i x (strandSucc i) = x (strand i) := by
  rw [shiftSigma_def, transposition_apply_strandSucc]

/-- `shiftSigma` leaves coordinates outside `{strand i, strandSucc i}` fixed. -/
theorem shiftSigma_of_ne {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) : shiftSigma i x k = x k := by
  rw [shiftSigma_def, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2]

/-- Permutation of `Fin n → ℤ` induced by a virtual generator `ρ_i`, mapping
`(x_i, x_{i+1}) ↦ (x_{i+1} - 1, x_i + 1)` and fixing all other coordinates. -/
def shiftRho {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n → ℤ) where
  toFun := shiftRhoFun i; invFun := shiftRhoFun i
  left_inv := shiftRhoFun_involutive i; right_inv := shiftRhoFun_involutive i

/-- Defining equation for `shiftRho`. -/
theorem shiftRho_def {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) (k : Fin n) :
    shiftRho i x k =
      if k = strand i then x (strandSucc i) - 1
      else if k = strandSucc i then x (strand i) + 1
      else x k := (rfl)

/-- `shiftRho` maps coordinate `strand i` to `x (strandSucc i) - 1`. -/
@[simp] theorem shiftRho_strand {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) :
    shiftRho i x (strand i) = x (strandSucc i) - 1 := by simp [shiftRho_def]

/-- `shiftRho` maps coordinate `strandSucc i` to `x (strand i) + 1`. -/
@[simp] theorem shiftRho_strandSucc {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) :
    shiftRho i x (strandSucc i) = x (strand i) + 1 := by
  simp [shiftRho_def, (strand_ne_strandSucc i).symm]

/-- `shiftRho` leaves coordinates outside `{strand i, strandSucc i}` fixed. -/
theorem shiftRho_of_ne {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) : shiftRho i x k = x k := by
  simp [shiftRho_def, hk1, hk2]

/-- `shiftRho i` is an involution in `Equiv.Perm (Fin n → ℤ)`. -/
@[simp] theorem shiftRho_mul_self {n : ℕ} (i : Fin (n - 1)) : shiftRho i * shiftRho i = 1 := by
  ext x k; exact congrFun (shiftRhoFun_involutive i x) k

/-- Adjacent classical shift generators satisfy the braid relation. -/
theorem shiftSigma_braid {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    shiftSigma i * shiftSigma j * shiftSigma i = shiftSigma j * shiftSigma i * shiftSigma j := by
  ext x k
  exact congrArg x (congrArg (fun π : Equiv.Perm (Fin n) ↦ π k)
    (transposition_braid (n := n) (Or.inl h)))

/-- Disjoint classical shift generators (`i + 2 ≤ j`) commute. -/
theorem shiftSigma_comm {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    shiftSigma i * shiftSigma j = shiftSigma j * shiftSigma i := by
  ext x k
  exact congrArg x (congrArg (fun π : Equiv.Perm (Fin n) ↦ π k)
    (transposition_mul_transposition_comm (n := n) (Or.inl h)).symm)

/-- Adjacent virtual shift generators satisfy the braid relation. -/
theorem shiftRho_braid {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    shiftRho i * shiftRho j * shiftRho i = shiftRho j * shiftRho i * shiftRho j := by
  have hsj := strand_eq_strandSucc_of_succ h; have h01 := strand_ne_strandSucc i
  have h02 := strand_ne_strandSucc_of_succ h
  have h12 : strandSucc i ≠ strandSucc j := hsj ▸ strand_ne_strandSucc j
  ext x k; simp only [Equiv.Perm.mul_apply]
  rcases eq_or_ne k (strand i) with rfl | h1
  · rw [shiftRho_strand, ← hsj, shiftRho_strand, shiftRho_of_ne i _ h02.symm h12.symm,
      shiftRho_of_ne j _ (hsj ▸ h01) h02, shiftRho_strand, ← hsj, shiftRho_strand]
  · rcases eq_or_ne k (strand j) with rfl | h2
    · rw [hsj, shiftRho_strandSucc, shiftRho_of_ne j _ (hsj ▸ h01) h02, shiftRho_strand,
        ← hsj, shiftRho_strand, shiftRho_of_ne i _ h02.symm h12.symm, shiftRho_strandSucc]; omega
    · rcases eq_or_ne k (strandSucc j) with rfl | h3
      · rw [shiftRho_of_ne i _ h02.symm h12.symm, shiftRho_strandSucc, hsj,
          shiftRho_strandSucc, shiftRho_strandSucc, hsj, shiftRho_strandSucc,
          shiftRho_of_ne j _ (hsj ▸ h01) h02]
      · have h2' : k ≠ strandSucc i := hsj ▸ h2
        rw [shiftRho_of_ne i _ h1 h2', shiftRho_of_ne j _ h2 h3, shiftRho_of_ne i _ h1 h2',
          shiftRho_of_ne j _ h2 h3, shiftRho_of_ne i _ h1 h2', shiftRho_of_ne j _ h2 h3]

private lemma loc_comm {n : ℕ} {i j : Fin (n - 1)} (f g : Equiv.Perm (Fin n → ℤ))
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i)
    (hf_fix : ∀ x {k}, k ≠ strand i → k ≠ strandSucc i → f x k = x k)
    (hf_dep : ∀ x y, x (strand i) = y (strand i) → x (strandSucc i) = y (strandSucc i) →
      f x (strand i) = f y (strand i) ∧ f x (strandSucc i) = f y (strandSucc i))
    (hg_fix : ∀ x {k}, k ≠ strand j → k ≠ strandSucc j → g x k = x k)
    (hg_dep : ∀ x y, x (strand j) = y (strand j) → x (strandSucc j) = y (strandSucc j) →
      g x (strand j) = g y (strand j) ∧ g x (strandSucc j) = g y (strandSucc j)) :
    f * g = g * f := by
  have h02 : strand i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have h03 : strand i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  have h12 : strandSucc i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have h13 : strandSucc i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  ext x k; simp only [Equiv.Perm.mul_apply]
  rcases eq_or_ne k (strand i) with rfl | h1
  · rw [hg_fix _ h02 h03]; exact (hf_dep (g x) x (hg_fix x h02 h03) (hg_fix x h12 h13)).1
  · rcases eq_or_ne k (strandSucc i) with rfl | h2
    · rw [hg_fix _ h12 h13]; exact (hf_dep (g x) x (hg_fix x h02 h03) (hg_fix x h12 h13)).2
    · rcases eq_or_ne k (strand j) with rfl | h3
      · rw [hf_fix _ h1 h2]
        exact (hg_dep (f x) x (hf_fix x h02.symm h12.symm) (hf_fix x h03.symm h13.symm)).1.symm
      · rcases eq_or_ne k (strandSucc j) with rfl | h4
        · rw [hf_fix _ h1 h2]
          exact (hg_dep (f x) x (hf_fix x h02.symm h12.symm) (hf_fix x h03.symm h13.symm)).2.symm
        · rw [hf_fix _ h1 h2, hg_fix _ h3 h4, hg_fix _ h3 h4, hf_fix _ h1 h2]

/-- Disjoint virtual shift generators (`i + 2 ≤ j`) commute. -/
theorem shiftRho_comm {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
    shiftRho i * shiftRho j = shiftRho j * shiftRho i :=
  loc_comm _ _ (Or.inl h) (shiftRho_of_ne i) (fun _ _ h1 h2 ↦ ⟨by simp [h2], by simp [h1]⟩)
    (shiftRho_of_ne j) (fun _ _ h1 h2 ↦ ⟨by simp [h2], by simp [h1]⟩)

/-- Disjoint classical and virtual shift generators (`|i - j| ≥ 2`) commute. -/
theorem shiftSigma_shiftRho_comm {n : ℕ} {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    shiftSigma i * shiftRho j = shiftRho j * shiftSigma i :=
  loc_comm _ _ h (shiftSigma_of_ne i) (fun _ _ h1 h2 ↦ ⟨by simp [h2], by simp [h1]⟩)
    (shiftRho_of_ne j) (fun _ _ h1 h2 ↦ ⟨by simp [h2], by simp [h1]⟩)

/-- Adjacent shift generators satisfy the mixed virtual Reidemeister III relation. -/
theorem shiftRho_shiftRho_shiftSigma {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    shiftRho i * shiftRho j * shiftSigma i = shiftSigma j * shiftRho i * shiftRho j := by
  have hsj := strand_eq_strandSucc_of_succ h
  have h01 := strand_ne_strandSucc i; have h02 := strand_ne_strandSucc_of_succ h
  have h12 : strandSucc i ≠ strandSucc j := hsj ▸ strand_ne_strandSucc j
  ext x k; simp only [Equiv.Perm.mul_apply]
  rcases eq_or_ne k (strand i) with rfl | h1
  · rw [shiftRho_strand, ← hsj, shiftRho_strand, shiftSigma_of_ne i _ h02.symm h12.symm,
      shiftSigma_of_ne j _ (hsj ▸ h01) h02, shiftRho_strand, ← hsj, shiftRho_strand]
  · rcases eq_or_ne k (strand j) with rfl | h2
    · rw [hsj, shiftRho_strandSucc, shiftRho_of_ne j _ (hsj ▸ h01) h02, shiftSigma_strand, ← hsj,
        shiftSigma_strand, shiftRho_of_ne i _ h02.symm h12.symm, shiftRho_strandSucc]
    · rcases eq_or_ne k (strandSucc j) with rfl | h3
      · rw [shiftRho_of_ne i _ h02.symm h12.symm, shiftRho_strandSucc, shiftSigma_strandSucc,
          hsj, shiftSigma_strandSucc, shiftRho_strandSucc, shiftRho_of_ne j _ (hsj ▸ h01) h02]
      · have h2' : k ≠ strandSucc i := hsj ▸ h2
        rw [shiftRho_of_ne i _ h1 h2', shiftRho_of_ne j _ h2 h3, shiftSigma_of_ne i _ h1 h2',
          shiftSigma_of_ne j _ h2 h3, shiftRho_of_ne i _ h1 h2', shiftRho_of_ne j _ h2 h3]

/-- The virtual-biquandle shift representation `VirtualBraidGroup n →* Equiv.Perm (Fin n → ℤ)`
sending `σ_i ↦ shiftSigma i` and `ρ_i ↦ shiftRho i`. -/
def shiftRepHom (n : ℕ) : VirtualBraidGroup n →* Equiv.Perm (Fin n → ℤ) :=
  lift shiftSigma shiftRho
    (fun h ↦ shiftSigma_comm (by omega)) shiftSigma_braid shiftRho_mul_self
    (fun h ↦ shiftRho_comm (by omega)) shiftRho_braid
    (fun h ↦ shiftSigma_shiftRho_comm (by omega)) shiftRho_shiftRho_shiftSigma

/-- `shiftRepHom n` maps `sigma i` to `shiftSigma i`. -/
@[simp, grind =] theorem shiftRepHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    shiftRepHom n (sigma i) = shiftSigma i := by rw [shiftRepHom, lift_sigma]

/-- `shiftRepHom n` maps `rho i` to `shiftRho i`. -/
@[simp, grind =] theorem shiftRepHom_rho {n : ℕ} (i : Fin (n - 1)) :
    shiftRepHom n (rho i) = shiftRho i := by rw [shiftRepHom, lift_rho]

end Homomorphisms

/-! ### 3. Welded Quotient and Free-Group Artin Faithfulness for `B_n` -/

section WeldedQuotient

/-- Canonical surjective quotient homomorphism `VirtualBraidGroup n →* WeldedBraidGroup n`
sending `sigma i ↦ WeldedBraidGroup.sigma i` and `rho i ↦ WeldedBraidGroup.rho i`. -/
def toWeldedBraidGroup (n : ℕ) : VirtualBraidGroup n →* WeldedBraidGroup n :=
  lift WeldedBraidGroup.sigma WeldedBraidGroup.rho
    (fun h ↦ WeldedBraidGroup.sigma_mul_sigma_comm (Or.inl (by omega)))
    (fun h ↦ WeldedBraidGroup.sigma_braid (Or.inl h))
    WeldedBraidGroup.rho_mul_self
    (fun h ↦ WeldedBraidGroup.rho_mul_rho_comm (Or.inl (by omega)))
    (fun h ↦ WeldedBraidGroup.rho_braid (Or.inl h))
    (fun h ↦ WeldedBraidGroup.sigma_mul_rho_comm (by
      rcases h with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)))
    (fun h ↦ WeldedBraidGroup.mixed_rel h)

/-- Evaluating `toWeldedBraidGroup n` on `sigma i` gives `WeldedBraidGroup.sigma i`. -/
@[simp, grind =] theorem toWeldedBraidGroup_sigma {n : ℕ} (i : Fin (n - 1)) :
    toWeldedBraidGroup n (sigma i) = WeldedBraidGroup.sigma i := by
  rw [toWeldedBraidGroup, lift_sigma]

/-- Evaluating `toWeldedBraidGroup n` on `rho i` gives `WeldedBraidGroup.rho i`. -/
@[simp, grind =] theorem toWeldedBraidGroup_rho {n : ℕ} (i : Fin (n - 1)) :
    toWeldedBraidGroup n (rho i) = WeldedBraidGroup.rho i := by
  rw [toWeldedBraidGroup, lift_rho]

/-- `toWeldedBraidGroup n` intertwines `ofBraid n` with `WeldedBraidGroup.ofBraid n`. -/
@[simp] theorem toWeldedBraidGroup_ofBraid (n : ℕ) :
    (toWeldedBraidGroup n).comp (ofBraid n) = WeldedBraidGroup.ofBraid n :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, ofBraid_sigma, toWeldedBraidGroup_sigma,
      WeldedBraidGroup.ofBraid_sigma]

/-- `toWeldedBraidGroup n` intertwines `ofPerm n` with `WeldedBraidGroup.ofPerm n`. -/
@[simp] theorem toWeldedBraidGroup_ofPerm (n : ℕ) :
    (toWeldedBraidGroup n).comp (ofPerm n) = WeldedBraidGroup.ofPerm n :=
  (TauCeti.permCoxeterSystem n).ext_simple fun i ↦ by
    rw [MonoidHom.comp_apply, TauCeti.permCoxeterSystem_simple, ofPerm_transposition,
      toWeldedBraidGroup_rho, WeldedBraidGroup.ofPerm_transposition]

/-- `permHom n` factors through `toWeldedBraidGroup n` and `WeldedBraidGroup.permHom n`. -/
@[simp] theorem permHom_toWeldedBraidGroup (n : ℕ) :
    (WeldedBraidGroup.permHom n).comp (toWeldedBraidGroup n) = permHom n :=
  hom_ext (fun i ↦ by simp) (fun i ↦ by simp)

/-- `toWeldedBraidGroup n` is surjective. -/
theorem toWeldedBraidGroup_surjective (n : ℕ) :
    Function.Surjective (toWeldedBraidGroup n) := by
  intro w
  induction w using WeldedBraidGroup.gen_induction_on with
  | one => exact ⟨1, map_one _⟩
  | sigma i => exact ⟨sigma i, toWeldedBraidGroup_sigma i⟩
  | rho i => exact ⟨rho i, toWeldedBraidGroup_rho i⟩
  | mul a b ha hb =>
    rcases ha with ⟨x, rfl⟩; rcases hb with ⟨y, rfl⟩; exact ⟨x * y, map_mul _ _ _⟩
  | inv a ha => rcases ha with ⟨x, rfl⟩; exact ⟨x⁻¹, map_inv _ _⟩

/-- The set of over-commute `(OC)` relators in `VirtualBraidGroup n`. -/
def ocRelSet (n : ℕ) : Set (VirtualBraidGroup n) :=
  { x | ∃ (i j : Fin (n - 1)), i.val + 1 = j.val ∧
    x = rho i * sigma j * sigma i * (sigma j * sigma i * rho j)⁻¹ }

/-- The kernel of `toWeldedBraidGroup n : VirtualBraidGroup n →* WeldedBraidGroup n` equals the
normal closure of the over-commute relators `ocRelSet n`. -/
theorem ker_toWeldedBraidGroup (n : ℕ) :
    (toWeldedBraidGroup n).ker = Subgroup.normalClosure (ocRelSet n) := by
  refine le_antisymm ?_ (Subgroup.normalClosure_le_normal ?_)
  · set K := Subgroup.normalClosure (ocRelSet n)
    let q : VirtualBraidGroup n →* VirtualBraidGroup n ⧸ K := QuotientGroup.mk' K
    have hoc : ∀ {i j : Fin (n - 1)}, i.val + 1 = j.val →
        q (rho i) * q (sigma j) * q (sigma i) = q (sigma j) * q (sigma i) * q (rho j) := by
      intro i j hij; apply eq_of_mul_inv_eq_one
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_inv, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i, j, hij, rfl⟩)
    let φ : WeldedBraidGroup n →* VirtualBraidGroup n ⧸ K :=
      WeldedBraidGroup.lift (fun i ↦ q (sigma i)) (fun i ↦ q (rho i))
        (fun h ↦ by rw [← map_mul, ← map_mul, sigma_mul_sigma_comm (Or.inl (by omega))])
        (fun h ↦ by simp only [← map_mul]; rw [sigma_braid (Or.inl h)])
        (fun i ↦ by simp only [← map_mul, rho_mul_self, map_one])
        (fun h ↦ by rw [← map_mul, ← map_mul, rho_mul_rho_comm (Or.inl (by omega))])
        (fun h ↦ by simp only [← map_mul]; rw [rho_braid (Or.inl h)])
        (fun h ↦ by rw [← map_mul, ← map_mul, sigma_mul_rho_comm (by omega)])
        (fun h ↦ by simp only [← map_mul]; rw [mixed_rel h]) hoc
    have hcomp : φ.comp (toWeldedBraidGroup n) = q := hom_ext
      (fun i ↦ by simp [φ]) (fun i ↦ by simp [φ])
    intro x hx
    have hqx : q x = 1 := by rw [← hcomp, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]
    exact (QuotientGroup.eq_one_iff x).mp hqx
  · rintro _ ⟨i, j, hij, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, map_mul, map_mul,
      toWeldedBraidGroup_rho, toWeldedBraidGroup_sigma, toWeldedBraidGroup_sigma,
      toWeldedBraidGroup_rho, WeldedBraidGroup.oc_rel hij, mul_inv_cancel]

/-- Canonical quotient isomorphism
`VirtualBraidGroup n ⧸ Subgroup.normalClosure (ocRelSet n) ≃* WeldedBraidGroup n`. -/
noncomputable def weldedQuotEquiv (n : ℕ) :
    VirtualBraidGroup n ⧸ Subgroup.normalClosure (ocRelSet n) ≃* WeldedBraidGroup n :=
  (QuotientGroup.quotientMulEquivOfEq (ker_toWeldedBraidGroup n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (toWeldedBraidGroup n)
      (toWeldedBraidGroup_surjective n))

/-- `weldedQuotEquiv n` evaluates on a coset `QuotientGroup.mk w` to `toWeldedBraidGroup n w`. -/
@[simp] theorem weldedQuotEquiv_mk (n : ℕ) (w : VirtualBraidGroup n) :
    weldedQuotEquiv n (QuotientGroup.mk w) = toWeldedBraidGroup n w := by
  simp [weldedQuotEquiv]; rfl

end WeldedQuotient

end VirtualBraidGroup

end Group

/-! ### 4. Free-Group Welded Artin Representation and Injectivity of `B_n → WB_n`, `B_n → VB_n` -/

namespace WeldedBraidGroup

section FreeArtinRep

private def freePermAut {n : ℕ} (i : Fin (n - 1)) : MulAut (FreeGroup (Fin n)) :=
  FreeGroup.freeGroupCongr (transposition i)

private lemma freePermAut_of {n : ℕ} (i : Fin (n - 1)) (k : Fin n) :
    freePermAut i (FreeGroup.of k) = FreeGroup.of (transposition i k) := by
  rw [freePermAut, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of]

private lemma graffArtinRep_sigma_eq_of_lt {n : ℕ} {i j : Fin (n - 1)} (hij : i.val + 1 < j.val) :
    graffArtinRep n (TauCeti.BraidGroup.sigma i) * graffArtinRep n (TauCeti.BraidGroup.sigma j) =
      graffArtinRep n (TauCeti.BraidGroup.sigma j) *
        graffArtinRep n (TauCeti.BraidGroup.sigma i) := by
  rw [← map_mul, ← map_mul, TauCeti.BraidGroup.sigma_mul_sigma_comm (Or.inl hij)]

private lemma graffArtinRep_sigma_braid {n : ℕ} {i j : Fin (n - 1)} (hij : i.val + 1 = j.val) :
    graffArtinRep n (TauCeti.BraidGroup.sigma i) * graffArtinRep n (TauCeti.BraidGroup.sigma j) *
        graffArtinRep n (TauCeti.BraidGroup.sigma i) =
      graffArtinRep n (TauCeti.BraidGroup.sigma j) * graffArtinRep n (TauCeti.BraidGroup.sigma i) *
        graffArtinRep n (TauCeti.BraidGroup.sigma j) := by
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, TauCeti.BraidGroup.sigma_braid (Or.inl hij)]

private lemma freePermAut_mul_self {n : ℕ} (i : Fin (n - 1)) :
    freePermAut i * freePermAut i = 1 := by
  apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro k
  change freePermAut i (freePermAut i (FreeGroup.of k)) = FreeGroup.of k
  rw [freePermAut_of, freePermAut_of]
  exact congrArg FreeGroup.of (congrArg (fun π : Equiv.Perm (Fin n) ↦ π k)
    (transposition_mul_self i))

private lemma freePermAut_comm {n : ℕ} {i j : Fin (n - 1)} (hij : i.val + 1 < j.val) :
    freePermAut i * freePermAut j = freePermAut j * freePermAut i := by
  apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro k
  change freePermAut i (freePermAut j (FreeGroup.of k)) =
    freePermAut j (freePermAut i (FreeGroup.of k))
  rw [freePermAut_of, freePermAut_of, freePermAut_of, freePermAut_of]
  exact congrArg FreeGroup.of (congrArg (fun π : Equiv.Perm (Fin n) ↦ π k)
    (transposition_mul_transposition_comm (Or.inl hij)))

private lemma freePermAut_braid {n : ℕ} {i j : Fin (n - 1)} (hij : i.val + 1 = j.val) :
    freePermAut i * freePermAut j * freePermAut i =
      freePermAut j * freePermAut i * freePermAut j := by
  apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro k
  change freePermAut i (freePermAut j (freePermAut i (FreeGroup.of k))) =
    freePermAut j (freePermAut i (freePermAut j (FreeGroup.of k)))
  simp only [freePermAut_of]
  exact congrArg FreeGroup.of (congrArg (fun π : Equiv.Perm (Fin n) ↦ π k)
    (transposition_braid (Or.inl hij)))

private lemma freePermAut_trans_strand {n : ℕ} (i : Fin (n - 1)) :
    freePermAut i (FreeGroup.of (strand i)) = FreeGroup.of (strandSucc i) := by
  rw [freePermAut_of, transposition_apply_strand]

private lemma freePermAut_trans_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    freePermAut i (FreeGroup.of (strandSucc i)) = FreeGroup.of (strand i) := by
  rw [freePermAut_of, transposition_apply_strandSucc]

private lemma freePermAut_trans_of_ne {n : ℕ} (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) :
    freePermAut i (FreeGroup.of k) = FreeGroup.of k := by
  rw [freePermAut_of, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2]

private lemma freeArtin_sigma_perm_comm {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    graffArtinRep n (TauCeti.BraidGroup.sigma i) * freePermAut j =
      freePermAut j * graffArtinRep n (TauCeti.BraidGroup.sigma i) := by
  apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro k
  change graffArtinRep n (TauCeti.BraidGroup.sigma i) (freePermAut j (FreeGroup.of k)) =
    freePermAut j (graffArtinRep n (TauCeti.BraidGroup.sigma i) (FreeGroup.of k))
  have hsi_sj : strand i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have hsi_ssj : strand i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  have hssi_sj : strandSucc i ≠ strand j := Fin.ne_of_val_ne (by simp; omega)
  have hssi_ssj : strandSucc i ≠ strandSucc j := Fin.ne_of_val_ne (by simp; omega)
  rcases eq_or_ne k (strand i) with rfl | hk1
  · rw [freePermAut_trans_of_ne j hsi_sj hsi_ssj, graffArtinRep_sigma_strand,
      freePermAut_trans_of_ne j hssi_sj hssi_ssj]
  · rcases eq_or_ne k (strandSucc i) with rfl | hk2
    · rw [freePermAut_trans_of_ne j hssi_sj hssi_ssj, graffArtinRep_sigma_strandSucc,
        map_mul, map_mul, map_inv, freePermAut_trans_of_ne j hssi_sj hssi_ssj,
        freePermAut_trans_of_ne j hsi_sj hsi_ssj]
    · rcases eq_or_ne k (strand j) with rfl | hk3
      · rw [freePermAut_trans_strand, graffArtinRep_sigma_of_ne i hsi_ssj.symm hssi_ssj.symm,
          graffArtinRep_sigma_of_ne i hsi_sj.symm hssi_sj.symm, freePermAut_trans_strand]
      · rcases eq_or_ne k (strandSucc j) with rfl | hk4
        · rw [freePermAut_trans_strandSucc, graffArtinRep_sigma_of_ne i hsi_sj.symm hssi_sj.symm,
            graffArtinRep_sigma_of_ne i hsi_ssj.symm hssi_ssj.symm, freePermAut_trans_strandSucc]
        · rw [freePermAut_trans_of_ne j hk3 hk4, graffArtinRep_sigma_of_ne i hk1 hk2,
            freePermAut_trans_of_ne j hk3 hk4]

private lemma freeArtin_mixed {n : ℕ} {i j : Fin (n - 1)} (hij : i.val + 1 = j.val) :
    freePermAut i * freePermAut j * graffArtinRep n (TauCeti.BraidGroup.sigma i) =
      graffArtinRep n (TauCeti.BraidGroup.sigma j) * freePermAut i * freePermAut j := by
  apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro k
  change freePermAut i (freePermAut j (graffArtinRep n (TauCeti.BraidGroup.sigma i)
      (FreeGroup.of k))) =
    graffArtinRep n (TauCeti.BraidGroup.sigma j) (freePermAut i (freePermAut j (FreeGroup.of k)))
  have hsj := strand_eq_strandSucc_of_succ hij; have h01 := strand_ne_strandSucc i
  have h02 := strand_ne_strandSucc_of_succ hij
  have h12 : strandSucc i ≠ strandSucc j := hsj ▸ strand_ne_strandSucc j
  rcases eq_or_ne k (strand i) with rfl | hk0
  · rw [graffArtinRep_sigma_strand, ← hsj, freePermAut_trans_strand,
      freePermAut_trans_of_ne i h02.symm h12.symm, freePermAut_trans_of_ne j (hsj ▸ h01) h02,
      freePermAut_trans_strand, ← hsj, graffArtinRep_sigma_strand]
  · rcases eq_or_ne k (strandSucc i) with rfl | hk1
    · rw [graffArtinRep_sigma_strandSucc]; simp only [map_mul, map_inv]
      rw [← hsj, freePermAut_trans_strand, freePermAut_trans_of_ne i h02.symm h12.symm,
        freePermAut_trans_of_ne j (hsj ▸ h01) h02, freePermAut_trans_strand,
        graffArtinRep_sigma_strandSucc, hsj]
    · rcases eq_or_ne k (strandSucc j) with rfl | hk2
      · rw [graffArtinRep_sigma_of_ne i hk0 hk1, freePermAut_trans_strandSucc j, hsj,
          freePermAut_trans_strandSucc i, graffArtinRep_sigma_of_ne j (hsj ▸ h01) h02]
      · rw [graffArtinRep_sigma_of_ne i hk0 hk1, freePermAut_trans_of_ne j (hsj ▸ hk1) hk2,
          freePermAut_trans_of_ne i hk0 hk1, graffArtinRep_sigma_of_ne j (hsj ▸ hk1) hk2]

private lemma freeArtin_oc {n : ℕ} {i j : Fin (n - 1)} (hij : i.val + 1 = j.val) :
    freePermAut i * graffArtinRep n (TauCeti.BraidGroup.sigma j) *
        graffArtinRep n (TauCeti.BraidGroup.sigma i) =
      graffArtinRep n (TauCeti.BraidGroup.sigma j) *
        graffArtinRep n (TauCeti.BraidGroup.sigma i) * freePermAut j := by
  apply MulEquiv.toMonoidHom_injective; apply FreeGroup.ext_hom; intro k
  change freePermAut i (graffArtinRep n (TauCeti.BraidGroup.sigma j)
      (graffArtinRep n (TauCeti.BraidGroup.sigma i) (FreeGroup.of k))) =
    graffArtinRep n (TauCeti.BraidGroup.sigma j) (graffArtinRep n (TauCeti.BraidGroup.sigma i)
      (freePermAut j (FreeGroup.of k)))
  have hsj := strand_eq_strandSucc_of_succ hij; have h01 := strand_ne_strandSucc i
  have h02 := strand_ne_strandSucc_of_succ hij
  have h12 : strandSucc i ≠ strandSucc j := hsj ▸ strand_ne_strandSucc j
  rcases eq_or_ne k (strand i) with rfl | hk0
  · rw [graffArtinRep_sigma_strand, ← hsj, graffArtinRep_sigma_strand,
      freePermAut_trans_of_ne i h02.symm h12.symm, freePermAut_trans_of_ne j (hsj ▸ h01) h02,
      graffArtinRep_sigma_strand, ← hsj, graffArtinRep_sigma_strand]
  · rcases eq_or_ne k (strandSucc i) with rfl | hk1
    · rw [graffArtinRep_sigma_strandSucc]; simp only [map_mul, map_inv]
      rw [← hsj, graffArtinRep_sigma_strand, graffArtinRep_sigma_of_ne j (hsj ▸ h01) h02,
        freePermAut_trans_of_ne i h02.symm h12.symm, freePermAut_trans_strand,
        freePermAut_trans_strand, graffArtinRep_sigma_of_ne i h02.symm h12.symm,
        graffArtinRep_sigma_strandSucc, hsj]
    · rcases eq_or_ne k (strandSucc j) with rfl | hk2
      · rw [graffArtinRep_sigma_of_ne i hk0 hk1, graffArtinRep_sigma_strandSucc j]
        simp only [map_mul, map_inv]
        rw [freePermAut_trans_of_ne i h02.symm h12.symm, hsj, freePermAut_trans_strandSucc i,
          freePermAut_trans_strandSucc j, hsj, graffArtinRep_sigma_strandSucc i]
        simp only [map_mul, map_inv]
        rw [← hsj, graffArtinRep_sigma_strand j, graffArtinRep_sigma_of_ne j (hsj ▸ h01) h02]
      · rw [graffArtinRep_sigma_of_ne i hk0 hk1, graffArtinRep_sigma_of_ne j (hsj ▸ hk1) hk2,
          freePermAut_trans_of_ne j (hsj ▸ hk1) hk2, freePermAut_trans_of_ne i hk0 hk1,
          graffArtinRep_sigma_of_ne i hk0 hk1, graffArtinRep_sigma_of_ne j (hsj ▸ hk1) hk2]

/-- The welded Artin representation on the full free group `FreeGroup (Fin n)`, sending
`sigma i ↦ TauCeti.BraidGroup.graffArtinRep n (TauCeti.BraidGroup.sigma i)` and
`rho i ↦ FreeGroup.freeGroupCongr (transposition i)`. -/
def freeArtinRep (n : ℕ) : WeldedBraidGroup n →* MulAut (FreeGroup (Fin n)) :=
  WeldedBraidGroup.lift (fun i ↦ graffArtinRep n (TauCeti.BraidGroup.sigma i)) freePermAut
    graffArtinRep_sigma_eq_of_lt graffArtinRep_sigma_braid
    freePermAut_mul_self freePermAut_comm freePermAut_braid
    freeArtin_sigma_perm_comm freeArtin_mixed freeArtin_oc

/-- Evaluating `freeArtinRep n` on `sigma i` gives
`graffArtinRep n (TauCeti.BraidGroup.sigma i)`. -/
@[simp, grind =] theorem freeArtinRep_sigma {n : ℕ} (i : Fin (n - 1)) :
    freeArtinRep n (WeldedBraidGroup.sigma i) = graffArtinRep n (TauCeti.BraidGroup.sigma i) := by
  rw [freeArtinRep, WeldedBraidGroup.lift_sigma]

/-- Evaluating `freeArtinRep n` on `rho i` gives `FreeGroup.freeGroupCongr (transposition i)`. -/
@[simp, grind =] theorem freeArtinRep_rho {n : ℕ} (i : Fin (n - 1)) :
    freeArtinRep n (WeldedBraidGroup.rho i) = FreeGroup.freeGroupCongr (transposition i) := by
  rw [freeArtinRep, WeldedBraidGroup.lift_rho]; rfl

/-- `freeArtinRep n` restricts along `WeldedBraidGroup.ofBraid n` to
`TauCeti.BraidGroup.graffArtinRep n`. -/
@[simp] theorem freeArtinRep_ofBraid (n : ℕ) :
    (freeArtinRep n).comp (WeldedBraidGroup.ofBraid n) = graffArtinRep n :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    rw [MonoidHom.comp_apply, WeldedBraidGroup.ofBraid_sigma, freeArtinRep_sigma]

/-- The canonical classical-to-welded homomorphism `WeldedBraidGroup.ofBraid n :
TauCeti.BraidGroup n →* WeldedBraidGroup n` is injective for every `n`. -/
theorem ofBraid_injective (n : ℕ) : Function.Injective (WeldedBraidGroup.ofBraid n) := by
  have hcomp : Function.Injective ((freeArtinRep n).comp (WeldedBraidGroup.ofBraid n)) := by
    rw [freeArtinRep_ofBraid]; exact graffArtinRep_injective n
  exact Function.Injective.of_comp hcomp

private def truncFinFour (n : ℕ) : Fin n → FreeGroup (Fin 4) := fun k ↦
  if k.val = 0 then FreeGroup.of 0 else if k.val = 1 then FreeGroup.of 1
  else if k.val = 2 then FreeGroup.of 2 else FreeGroup.of 3

/-- For every `n ≥ 3`, the under-commute relation `(UC)` fails in `WeldedBraidGroup n`:
$\rho_1 \sigma_0 \sigma_1 \ne \sigma_0 \sigma_1 \rho_0$. -/
theorem not_uc_rel_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    WeldedBraidGroup.rho (n := n) ⟨1, by omega⟩ * WeldedBraidGroup.sigma ⟨0, by omega⟩ *
        WeldedBraidGroup.sigma ⟨1, by omega⟩ ≠
      WeldedBraidGroup.sigma ⟨0, by omega⟩ * WeldedBraidGroup.sigma ⟨1, by omega⟩ *
        WeldedBraidGroup.rho ⟨0, by omega⟩ := by
  intro h
  set i₀ : Fin (n - 1) := ⟨0, by omega⟩; set i₁ : Fin (n - 1) := ⟨1, by omega⟩
  have hsj : strand i₁ = strandSucc i₀ := strand_eq_strandSucc_of_succ (i := i₀) (j := i₁) rfl
  have hk0 : (⟨0, by omega⟩ : Fin n) = strand i₀ := Fin.ext (by simp [i₀])
  have hk1 : (⟨1, by omega⟩ : Fin n) = strand i₁ := Fin.ext (by simp [i₁])
  have hk2 : (⟨2, by omega⟩ : Fin n) = strandSucc i₁ := Fin.ext (by simp [i₁])
  let φ : FreeGroup (Fin n) →* FreeGroup (Fin 4) := FreeGroup.lift (truncFinFour n)
  have hev := congrArg
    (fun w : WeldedBraidGroup n ↦ φ (freeArtinRep n w (FreeGroup.of (strandSucc i₁)))) h
  have h02 := strand_ne_strandSucc_of_succ (i := i₀) (j := i₁) rfl
  have h12 : strandSucc i₀ ≠ strandSucc i₁ := hsj ▸ strand_ne_strandSucc i₁
  have hs0_2 := graffArtinRep_sigma_of_ne i₀ h02.symm h12.symm
  have hs0_1 : graffArtinRep n (TauCeti.BraidGroup.sigma i₀) (FreeGroup.of (strand i₁)) =
      (FreeGroup.of (strand i₁))⁻¹ * FreeGroup.of (strand i₀) * FreeGroup.of (strand i₁) := by
    rw [hsj]; exact graffArtinRep_sigma_strandSucc i₀
  simp only [map_mul, MulAut.mul_apply, freeArtinRep_rho, freeArtinRep_sigma] at hev
  change φ (freePermAut i₁ (graffArtinRep n (TauCeti.BraidGroup.sigma i₀)
      (graffArtinRep n (TauCeti.BraidGroup.sigma i₁) (FreeGroup.of (strandSucc i₁))))) =
    φ (graffArtinRep n (TauCeti.BraidGroup.sigma i₀) (graffArtinRep n (TauCeti.BraidGroup.sigma i₁)
      (freePermAut i₀ (FreeGroup.of (strandSucc i₁))))) at hev
  rw [graffArtinRep_sigma_strandSucc i₁, freePermAut_trans_of_ne i₀ h02.symm h12.symm,
    graffArtinRep_sigma_strandSucc i₁] at hev
  simp only [map_mul, map_inv] at hev; rw [hs0_2, hs0_1] at hev; simp only [map_mul, map_inv] at hev
  rw [freePermAut_trans_strandSucc i₁, freePermAut_trans_strand i₁,
    freePermAut_trans_of_ne i₁ (hsj ▸ strand_ne_strandSucc i₀) h02, ← hk0, ← hk1, ← hk2] at hev
  simp only [φ, FreeGroup.lift_apply_of, truncFinFour] at hev
  have hne : ((FreeGroup.of (1 : Fin 4))⁻¹ * (FreeGroup.of 2)⁻¹ * FreeGroup.of 0 *
      FreeGroup.of 2 * FreeGroup.of 1).toWord ≠
      ((FreeGroup.of (2 : Fin 4))⁻¹ * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 *
      FreeGroup.of 1 * FreeGroup.of 2).toWord := by decide
  exact hne (congrArg FreeGroup.toWord (by simpa [mul_assoc] using hev))

end FreeArtinRep

end WeldedBraidGroup

namespace Group

namespace VirtualBraidGroup

section InjectivityAndNonVacuity

/-- The canonical classical-to-virtual homomorphism `VirtualBraidGroup.ofBraid n :
TauCeti.BraidGroup n →* VirtualBraidGroup n` is injective for every `n`. -/
theorem ofBraid_injective (n : ℕ) : Function.Injective (ofBraid n) :=
  Function.Injective.of_comp (f := toWeldedBraidGroup n)
    (by simpa only [← MonoidHom.coe_comp, toWeldedBraidGroup_ofBraid] using
      WeldedBraidGroup.ofBraid_injective n)

private def alexSigmaFun {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) (k : Fin n) : ℤ :=
  if k = strand i then x (strandSucc i)
  else if k = strandSucc i then 2 * x (strandSucc i) - x (strand i) else x k

private def alexSigmaInvFun {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) (k : Fin n) : ℤ :=
  if k = strand i then 2 * x (strand i) - x (strandSucc i)
  else if k = strandSucc i then x (strand i) else x k

private def alexSigma {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n → ℤ) where
  toFun := alexSigmaFun i; invFun := alexSigmaInvFun i
  left_inv x := funext fun k ↦ by
    have hne := strand_ne_strandSucc i
    dsimp only [alexSigmaFun, alexSigmaInvFun]; split_ifs <;> simp_all
  right_inv x := funext fun k ↦ by
    have hne := strand_ne_strandSucc i
    dsimp only [alexSigmaFun, alexSigmaInvFun]; split_ifs <;> simp_all

private lemma alexSigma_strand {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) :
    alexSigma i x (strand i) = x (strandSucc i) := by simp [alexSigma, alexSigmaFun]

private lemma alexSigma_strandSucc {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) :
    alexSigma i x (strandSucc i) = 2 * x (strandSucc i) - x (strand i) := by
  simp [alexSigma, alexSigmaFun, (strand_ne_strandSucc i).symm]

private lemma alexSigma_of_ne {n : ℕ} (i : Fin (n - 1)) (x : Fin n → ℤ) {k : Fin n}
    (h1 : k ≠ strand i) (h2 : k ≠ strandSucc i) : alexSigma i x k = x k := by
  simp [alexSigma, alexSigmaFun, h1, h2]

private def alexVirtualRep (n : ℕ) : VirtualBraidGroup n →* Equiv.Perm (Fin n → ℤ) :=
  let depA : ∀ i x y, x (strand i) = y (strand i) → x (strandSucc i) = y (strandSucc i) →
      alexSigma i x (strand i) = alexSigma i y (strand i) ∧
        alexSigma i x (strandSucc i) = alexSigma i y (strandSucc i) := fun _ _ _ h1 h2 ↦
    ⟨by rw [alexSigma_strand, alexSigma_strand, h2],
     by rw [alexSigma_strandSucc, alexSigma_strandSucc, h1, h2]⟩
  lift alexSigma shiftRho
    (fun h ↦ loc_comm _ _ (Or.inl (by omega))
      (alexSigma_of_ne _) (depA _) (alexSigma_of_ne _) (depA _))
    (fun {i j} hij ↦ by
      have hsj := strand_eq_strandSucc_of_succ hij; have h01 := strand_ne_strandSucc i
      have h02 := strand_ne_strandSucc_of_succ hij
      have h12 : strandSucc i ≠ strandSucc j := hsj ▸ strand_ne_strandSucc j
      ext x k; simp only [Equiv.Perm.mul_apply]
      rcases eq_or_ne k (strand i) with rfl | h1
      · rw [alexSigma_strand, ← hsj, alexSigma_strand, alexSigma_of_ne i _ h02.symm h12.symm,
          alexSigma_of_ne j _ (hsj ▸ h01) h02, alexSigma_strand, ← hsj, alexSigma_strand]
      · rcases eq_or_ne k (strand j) with rfl | h2
        · rw [hsj, alexSigma_strandSucc, ← hsj, alexSigma_strand,
            alexSigma_of_ne i _ h02.symm h12.symm, alexSigma_of_ne j _ (hsj ▸ h01) h02,
            alexSigma_strand, alexSigma_strand, alexSigma_of_ne i _ h02.symm h12.symm,
            alexSigma_strandSucc, hsj]
        · rcases eq_or_ne k (strandSucc j) with rfl | h3
          · simp only [alexSigma_of_ne i _ h02.symm h12.symm, alexSigma_strandSucc, hsj]
            simp only [← hsj, alexSigma_strand, alexSigma_of_ne j _ (hsj ▸ h01) h02]; omega
          · have h2' : k ≠ strandSucc i := hsj ▸ h2
            rw [alexSigma_of_ne i _ h1 h2', alexSigma_of_ne j _ h2 h3, alexSigma_of_ne i _ h1 h2',
              alexSigma_of_ne j _ h2 h3, alexSigma_of_ne i _ h1 h2', alexSigma_of_ne j _ h2 h3])
    shiftRho_mul_self (fun h ↦ shiftRho_comm (by omega)) shiftRho_braid
    (fun h ↦ loc_comm _ _ (by omega) (alexSigma_of_ne _) (depA _) (shiftRho_of_ne _)
      (fun _ _ h1 h2 ↦ ⟨by simp [h2], by simp [h1]⟩))
    (fun {i j} hij ↦ by
      have hsj := strand_eq_strandSucc_of_succ hij; have h01 := strand_ne_strandSucc i
      have h02 := strand_ne_strandSucc_of_succ hij
      have h12 : strandSucc i ≠ strandSucc j := hsj ▸ strand_ne_strandSucc j
      ext x k; simp only [Equiv.Perm.mul_apply]
      rcases eq_or_ne k (strand i) with rfl | h1
      · rw [shiftRho_strand, ← hsj, shiftRho_strand, alexSigma_of_ne i _ h02.symm h12.symm,
          alexSigma_of_ne j _ (hsj ▸ h01) h02, shiftRho_strand, ← hsj, shiftRho_strand]
      · rcases eq_or_ne k (strand j) with rfl | h2
        · rw [hsj, shiftRho_strandSucc, shiftRho_of_ne j _ (hsj ▸ h01) h02, alexSigma_strand,
            ← hsj, alexSigma_strand, shiftRho_of_ne i _ h02.symm h12.symm, shiftRho_strandSucc]
        · rcases eq_or_ne k (strandSucc j) with rfl | h3
          · rw [shiftRho_of_ne i _ h02.symm h12.symm, shiftRho_strandSucc, alexSigma_strandSucc,
              shiftRho_of_ne i _ h02.symm h12.symm, shiftRho_strandSucc, hsj, alexSigma_strandSucc,
              shiftRho_strandSucc, shiftRho_of_ne j _ (hsj ▸ h01) h02]; omega
          · have h2' : k ≠ strandSucc i := hsj ▸ h2
            rw [shiftRho_of_ne i _ h1 h2', shiftRho_of_ne j _ h2 h3, alexSigma_of_ne i _ h1 h2',
              alexSigma_of_ne j _ h2 h3, shiftRho_of_ne i _ h1 h2', shiftRho_of_ne j _ h2 h3])

/-- For every `n ≥ 3`, the over-commute relation `(OC)` fails in `VirtualBraidGroup n`:
$\rho_0 \sigma_1 \sigma_0 \ne \sigma_1 \sigma_0 \rho_1$. -/
theorem not_oc_rel_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    rho (n := n) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩ ≠
      sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩ * rho ⟨1, by omega⟩ := by
  intro h
  set i₀ : Fin (n - 1) := ⟨0, by omega⟩; set i₁ : Fin (n - 1) := ⟨1, by omega⟩
  have hsj : strand i₁ = strandSucc i₀ := strand_eq_strandSucc_of_succ (i := i₀) (j := i₁) rfl
  have h01 := strand_ne_strandSucc i₀
  have h02 := strand_ne_strandSucc_of_succ (i := i₀) (j := i₁) rfl
  have h12 : strandSucc i₀ ≠ strandSucc i₁ := hsj ▸ strand_ne_strandSucc i₁
  have hev := congrArg
    (fun w : VirtualBraidGroup n ↦ alexVirtualRep n w (fun _ ↦ 0) (strandSucc i₁)) h
  simp only [map_mul, Equiv.Perm.mul_apply, alexVirtualRep, lift_rho, lift_sigma,
    shiftRho_of_ne i₀ _ h02.symm h12.symm, alexSigma_strandSucc,
    alexSigma_of_ne i₀ _ h02.symm h12.symm, hsj] at hev
  rw [← hsj, shiftRho_strandSucc, shiftRho_strand, shiftRho_of_ne i₁ _ (hsj ▸ h01) h02] at hev
  omega

/-- For every `n ≥ 3`, the welded quotient `toWeldedBraidGroup n` is not injective. -/
theorem not_injective_toWeldedBraidGroup {n : ℕ} (hn : 3 ≤ n) :
    ¬ Function.Injective (toWeldedBraidGroup n) := fun hinj ↦
  not_oc_rel_of_three_le hn <| hinj <| by
    simp only [map_mul, toWeldedBraidGroup_rho, toWeldedBraidGroup_sigma]
    exact WeldedBraidGroup.oc_rel (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) rfl

/-- Non-vacuity witness: in `VirtualBraidGroup 3`, `sigma 0` differs from `rho 0`. -/
theorem sigma_ne_rho_three : sigma (0 : Fin (3 - 1)) ≠ rho (0 : Fin (3 - 1)) := fun h ↦
  WeldedBraidGroup.sigma_ne_rho_three (by simpa using congrArg (toWeldedBraidGroup 3) h)

/-- Every classical crossing generator `sigma i` is nontrivial in `VirtualBraidGroup n`. -/
theorem sigma_ne_one {n : ℕ} (i : Fin (n - 1)) : sigma i ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun b ↦ Multiplicative.toAdd (sigmaExponentSum n b)) h
  simp only [sigmaExponentSum_sigma, toAdd_ofAdd, map_one, toAdd_one] at h1; exact one_ne_zero h1

/-- Every virtual crossing generator `rho i` is nontrivial in `VirtualBraidGroup n`. -/
theorem rho_ne_one {n : ℕ} (i : Fin (n - 1)) : rho i ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun b ↦ permHom n b (strand i)) h
  rw [permHom_rho, map_one, Equiv.Perm.one_apply, transposition_apply_strand] at h1
  exact strand_ne_strandSucc i h1.symm

/-- Every virtual crossing generator `rho i` has exact order `2` in `VirtualBraidGroup n`. -/
theorem orderOf_rho {n : ℕ} (i : Fin (n - 1)) : orderOf (rho i) = 2 :=
  orderOf_eq_prime (by rw [pow_two, rho_mul_self]) (rho_ne_one i)

/-- Every classical generator `sigma i` differs from every virtual generator `rho j` in
`VirtualBraidGroup n`. -/
theorem sigma_ne_rho {n : ℕ} (i j : Fin (n - 1)) : sigma i ≠ rho j := fun h ↦ by
  have h1 := congrArg (fun b ↦ Multiplicative.toAdd (sigmaExponentSum n b)) h
  simp only [sigmaExponentSum_sigma, sigmaExponentSum_rho, toAdd_ofAdd, toAdd_one] at h1
  exact one_ne_zero h1

/-- Distinct generator indices give distinct classical crossings `sigma i` in
`VirtualBraidGroup n`. -/
theorem sigma_injective {n : ℕ} : Function.Injective (sigma (n := n)) := fun _ _ hij ↦
  transposition_injective (by simpa only [permHom_sigma] using congrArg (permHom n) hij)

/-- Distinct generator indices give distinct virtual crossings `rho i` in
`VirtualBraidGroup n`. -/
theorem rho_injective {n : ℕ} : Function.Injective (rho (n := n)) := fun _ _ hij ↦
  transposition_injective (by simpa only [permHom_rho] using congrArg (permHom n) hij)

/-- Every classical crossing generator `sigma i` has infinite order (`orderOf (sigma i) = 0`) in
`VirtualBraidGroup n`. -/
theorem orderOf_sigma_eq_zero {n : ℕ} (i : Fin (n - 1)) : orderOf (sigma i) = 0 := by
  rw [orderOf_eq_zero_iff']; intro k hk hpow
  have h1 := congrArg (fun b ↦ Multiplicative.toAdd (sigmaExponentSum n b)) hpow
  simp only [map_pow, sigmaExponentSum_sigma, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one,
    map_one, toAdd_one] at h1; omega

/-- An integer power of a classical generator `sigma i` is trivial only when the exponent is `0`. -/
@[simp] theorem sigma_zpow_eq_one_iff {n : ℕ} (i : Fin (n - 1)) (k : ℤ) :
    sigma i ^ k = 1 ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zpow_zero]⟩
  have h1 := congrArg (fun b ↦ Multiplicative.toAdd (sigmaExponentSum n b)) h; simpa using h1

/-- A natural power of a classical generator `sigma i` is trivial only when the exponent is `0`. -/
@[simp] theorem sigma_pow_eq_one_iff {n : ℕ} (i : Fin (n - 1)) (k : ℕ) :
    sigma i ^ k = 1 ↔ k = 0 := by
  rw [← zpow_natCast, sigma_zpow_eq_one_iff, Int.natCast_eq_zero]

/-- A classical crossing `sigma i` and virtual crossing `rho i` at the same index never commute. -/
theorem not_commute_sigma_rho {n : ℕ} (i : Fin (n - 1)) : ¬ Commute (sigma i) (rho i) := fun hc ↦ by
  have h1 := congrArg (fun w ↦ shiftRepHom n w (fun _ ↦ 0) (strand i)) hc.eq
  simp only [map_mul, shiftRepHom_sigma, shiftRepHom_rho, Equiv.Perm.mul_apply,
    shiftSigma_strand, shiftRho_strandSucc, shiftRho_strand, shiftSigma_strandSucc] at h1; omega

private theorem not_commute_permHom {n : ℕ} {a b : VirtualBraidGroup n} {i j : Fin (n - 1)}
    (ha : permHom n a = transposition i) (hb : permHom n b = transposition j)
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : ¬ Commute a b := by
  suffices hfwd : ∀ {x y : VirtualBraidGroup n} {p q : Fin (n - 1)},
      permHom n x = transposition p → permHom n y = transposition q →
      (p : ℕ) + 1 = q → ¬ Commute x y from
    h.elim (hfwd ha hb) (fun h' hc ↦ hfwd hb ha h' hc.symm)
  intro x y p q hx hy hpq hc
  have h1 := congrArg (fun w ↦ permHom n w (strand p)) hc.eq
  simp only [map_mul, hx, hy, transposition_eq_swap, strand_eq_strandSucc_of_succ hpq,
    Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (strand_ne_strandSucc p)
      (strand_ne_strandSucc_of_succ hpq), Equiv.swap_apply_left] at h1
  exact strandSucc_ne_strandSucc (Fin.ne_of_val_ne (by omega)) h1

/-- A classical crossing `sigma i` and a virtual crossing `rho j` commute iff `|i - j| ≥ 2`. -/
theorem commute_sigma_rho_iff {n : ℕ} {i j : Fin (n - 1)} :
    Commute (sigma i) (rho j) ↔ (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by
  refine ⟨fun hcomm ↦ ?_, fun h ↦ sigma_mul_rho_comm h⟩
  by_contra hnot; rcases eq_or_ne i j with rfl | hne
  · exact not_commute_sigma_rho i hcomm
  · exact not_commute_permHom (permHom_sigma i) (permHom_rho j)
      (by have := Fin.val_ne_of_ne hne; omega) hcomm

/-- Adjacent classical crossings do not commute. -/
theorem not_commute_sigma {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    ¬ Commute (sigma i) (sigma j) := not_commute_permHom (permHom_sigma i) (permHom_sigma j) h

/-- Adjacent virtual crossings do not commute. -/
theorem not_commute_rho {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    ¬ Commute (rho i) (rho j) := not_commute_permHom (permHom_rho i) (permHom_rho j) h

/-- For `n ≥ 2`, `VirtualBraidGroup n` is nonabelian (witnessed by `σ_0` and `ρ_0`). -/
theorem exists_not_commute {n : ℕ} (h : 2 ≤ n) : ∃ a b : VirtualBraidGroup n, ¬ Commute a b :=
  ⟨sigma ⟨0, by omega⟩, rho ⟨0, by omega⟩, not_commute_sigma_rho ⟨0, by omega⟩⟩

/-- An integer power of a classical crossing `sigma i` is pure iff its exponent is even. -/
theorem sigma_zpow_mem_pureSubgroup_iff {n : ℕ} (i : Fin (n - 1)) (k : ℤ) :
    sigma i ^ k ∈ pureSubgroup n ↔ Even k := by
  have horder : orderOf (transposition i) = 2 := by
    rw [transposition_eq_swap]
    exact (Equiv.Perm.swap_isSwap_iff.mpr (strand_ne_strandSucc i)).orderOf
  rw [mem_pureSubgroup_iff, map_zpow, permHom_sigma, ← orderOf_dvd_iff_zpow_eq_one, horder]
  exact even_iff_two_dvd.symm

/-- A natural power of a classical crossing `sigma i` is pure iff its exponent is even. -/
theorem sigma_pow_mem_pureSubgroup_iff {n : ℕ} (i : Fin (n - 1)) (k : ℕ) :
    sigma i ^ k ∈ pureSubgroup n ↔ Even k := by
  simpa only [zpow_natCast, Int.even_natCast] using sigma_zpow_mem_pureSubgroup_iff i (k : ℤ)

/-- The square of any classical elementary crossing is a pure virtual braid. -/
theorem sigma_sq_mem_pureSubgroup {n : ℕ} (i : Fin (n - 1)) : sigma i ^ 2 ∈ pureSubgroup n := by
  rw [sigma_pow_mem_pureSubgroup_iff]; exact even_two

/-- No classical elementary crossing is a pure virtual braid. -/
theorem sigma_not_mem_pureSubgroup {n : ℕ} (i : Fin (n - 1)) :
    sigma i ∉ pureSubgroup n := fun h ↦ by
  simpa [even_iff_two_dvd] using (sigma_pow_mem_pureSubgroup_iff i 1).mp (by simpa using h)

/-- No virtual elementary crossing is a pure virtual braid. -/
theorem rho_not_mem_pureSubgroup {n : ℕ} (i : Fin (n - 1)) :
    rho i ∉ pureSubgroup n := fun h ↦ by
  have h0 := congrArg (fun π : Equiv.Perm (Fin n) ↦ π (strand i)) (mem_pureSubgroup_iff.mp h)
  simp only [permHom_rho, transposition_apply_strand, Equiv.Perm.one_apply] at h0
  exact (strand_ne_strandSucc i).symm h0

/-- For `n ≥ 2`, the classical exponent-sum homomorphism `sigmaExponentSum n` is surjective. -/
theorem sigmaExponentSum_surjective {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (sigmaExponentSum n) := fun z ↦
  ⟨sigma ⟨0, by omega⟩ ^ Multiplicative.toAdd z, by
    rw [map_zpow, sigmaExponentSum_sigma, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩

/-- For `n ≥ 2`, the virtual parity homomorphism `virtParityHom n` is surjective. -/
theorem virtParityHom_surjective {n : ℕ} (hn : 2 ≤ n) :
    Function.Surjective (virtParityHom n) := fun z ↦ by
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases hz2 (Multiplicative.toAdd z) with h0 | h1
  · exact ⟨1, by rw [map_one]; exact congrArg Multiplicative.ofAdd h0.symm⟩
  · exact ⟨rho ⟨0, by omega⟩, by
      rw [virtParityHom_rho]; exact congrArg Multiplicative.ofAdd h1.symm⟩

/-- For `n ≥ 2`, `VirtualBraidGroup n` is nontrivial. -/
theorem nontrivial_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (VirtualBraidGroup n) :=
  ⟨⟨sigma ⟨0, by omega⟩, 1, sigma_ne_one _⟩⟩

end InjectivityAndNonVacuity

end VirtualBraidGroup

end Group

end PaperLib
