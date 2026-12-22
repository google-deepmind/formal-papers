module

public import PaperLib.GroupTheory.Nilpotent.HirschLength
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

import PaperLib.GroupTheory.Nilpotent.ResidualFiniteness
import PaperLib.GroupTheory.QuotientGroup.Saturation
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.GroupTheory.FiniteAbelian.TorsionFree

/-!
# Mal'cev Bases and Hall's Polynomial Multiplication Theorem

A **Mal'cev basis** of `G` is a tuple `a : Fin m → G` such that `Group.malcevProd a`
(`x ↦ ∏ i, a i ^ x i`) is bijective, every trailing subgroup `H_i = ⟨a_j | i ≤ j⟩`
(`Group.malcevSubgroup a i`) is normal, and `[G, H_i] ≤ H_{i+1}` for all `i : Fin m`.

## Main declarations

- `Group.malcevProd`, `Group.malcevSubgroup`, `Group.IsMalcevBasis`, `Group.IsMalcevBasis.coords`:
  Mal'cev canonical product, trailing filtration, predicate, and coordinate inverse.
- `Group.IsMalcevBasis.isNilpotent`, `Group.IsMalcevBasis.fg`,
  `Group.IsMalcevBasis.isMulTorsionFree`, `Group.IsMalcevBasis.hirschLength_eq`,
  `Group.IsMalcevBasis.canonicalHom`, `Group.IsMalcevBasis.quotientLast`,
  `Group.IsMalcevBasis.quotientLast_canonicalHom`, `Group.IsMalcevBasis.centralExtensionLift`:
  structural properties, Hirsch length identification, quotients, and central `ℤ`-lifts.
- `Group.exists_isMalcevBasis_of_fg_isNilpotent_isMulTorsionFree`,
  `Group.exists_isMalcevBasis_hirschLength_of_fg_isNilpotent_isMulTorsionFree`: existence for
  finitely generated torsion-free nilpotent groups.
- `Group.IsMalcevBasis.exists_mvPolynomial_mul`, `Group.IsMalcevBasis.exists_mvPolynomial_zpow`:
  Hall's polynomial multiplication and powering theorem.
- `Group.isMalcevBasis_fin_two_multiplicative_int`, `TauCeti.HeisenbergGroup.isMalcevBasis_int`,
  `Group.not_isMalcevBasis_dihedralGroup_zero`: `[Nontrivial]` witnesses.

## References

* Forrest Glebe, *Frobenius Non-Stability of Nilpotent Groups*, arXiv:2209.05425 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Group

/-! ### 1. Mal'cev Products, Subgroups, Predicate, and Coordinates -/

section MalcevDef

variable {G H : Type*} [Group G] [Group H]

/-- The ordered Mal'cev canonical product `(List.ofFn fun i : Fin m ↦ a i ^ x i).prod`
associated to a tuple `a : Fin m → G` and integer coordinate vector `x : Fin m → ℤ`. -/
def malcevProd {m : ℕ} (a : Fin m → G) (x : Fin m → ℤ) : G :=
  (List.ofFn fun i : Fin m ↦ a i ^ x i).prod

/-- Definitional unfolding of `Group.malcevProd`. -/
theorem malcevProd_def {m : ℕ} (a : Fin m → G) (x : Fin m → ℤ) :
    malcevProd a x = (List.ofFn fun i : Fin m ↦ a i ^ x i).prod := rfl

/-- Over `Fin 0`, `malcevProd a x = 1`. -/
@[simp] theorem malcevProd_zero (a : Fin 0 → G) (x : Fin 0 → ℤ) : malcevProd a x = 1 := rfl

/-- Prepending an element and exponent via `Fin.cons` multiplies on the left. -/
@[simp] theorem malcevProd_cons {m : ℕ} (g : G) (a : Fin m → G) (k : ℤ) (x : Fin m → ℤ) :
    malcevProd (Fin.cons g a) (Fin.cons k x) = g ^ k * malcevProd a x := by
  simp [malcevProd_def, List.ofFn_succ]

/-- Appending an element and exponent via `Fin.snoc` multiplies on the right. -/
@[simp] theorem malcevProd_snoc {m : ℕ} (a : Fin m → G) (g : G) (x : Fin m → ℤ) (k : ℤ) :
    malcevProd (Fin.snoc a g) (Fin.snoc x k) = malcevProd a x * g ^ k := by
  rw [malcevProd_def, malcevProd_def, List.ofFn_succ', List.prod_concat]; simp

/-- For the constant `1` basis tuple, `malcevProd 1 x = 1`. -/
@[simp] theorem malcevProd_one {m : ℕ} (x : Fin m → ℤ) : malcevProd (1 : Fin m → G) x = 1 := by
  induction m with | zero => rfl | succ _ _ => simp [malcevProd_def, List.ofFn_succ]

/-- For the zero coordinate vector `0 : Fin m → ℤ`, `malcevProd a 0 = 1`. -/
@[simp] theorem malcevProd_zero_right {m : ℕ} (a : Fin m → G) : malcevProd a 0 = 1 := by
  induction m with | zero => rfl | succ _ _ => simp [malcevProd_def, List.ofFn_succ]

private lemma list_ofFn_prod_eq_one {m : ℕ} {u : Fin m → G} (hu : ∀ i, u i = 1) :
    (List.ofFn u).prod = 1 := by
  induction m with | zero => rfl | succ _ ih => simp [List.ofFn_succ, hu 0, ih fun i ↦ hu i.succ]

private lemma list_ofFn_prod_single {m : ℕ} (u : Fin m → G) (i : Fin m)
    (hu : ∀ j, j ≠ i → u j = 1) : (List.ofFn u).prod = u i := by
  induction m with | zero => exact Fin.elim0 i | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons]; induction i using Fin.cases with
    | zero => simp [list_ofFn_prod_eq_one fun j ↦ hu j.succ (Fin.succ_ne_zero j)]
    | succ i' =>
      rw [hu 0 (Fin.succ_ne_zero i').symm, one_mul]
      exact ih (u ∘ Fin.succ) i' fun j hj ↦ hu j.succ fun h ↦ hj (Fin.succ_injective _ h)

/-- Evaluating `malcevProd a` at a single-coordinate vector `fun j ↦ if i = j then k else 0`
gives `a i ^ k`. -/
@[simp] theorem malcevProd_single {m : ℕ} (a : Fin m → G) (i : Fin m) (k : ℤ) :
    malcevProd a (fun j ↦ if i = j then k else 0) = a i ^ k := by
  rw [malcevProd_def, list_ofFn_prod_single _ i fun j hj ↦ by simp [hj.symm]]; simp

/-- Group homomorphisms commute with `malcevProd`. -/
theorem malcevProd_map {m : ℕ} (f : G →* H) (a : Fin m → G) (x : Fin m → ℤ) :
    f (malcevProd a x) = malcevProd (f ∘ a) x := by
  simp [malcevProd_def, map_list_prod, List.map_ofFn, Function.comp_def]

/-- The `i`-th trailing subgroup `malcevSubgroup a i` generated by `{a j | i.val ≤ j.val}`. -/
def malcevSubgroup {m : ℕ} (a : Fin m → G) (i : Fin (m + 1)) : Subgroup G :=
  Subgroup.closure {g | ∃ j : Fin m, i.val ≤ j.val ∧ g = a j}

/-- Definitional unfolding of `Group.malcevSubgroup`. -/
theorem malcevSubgroup_def {m : ℕ} (a : Fin m → G) (i : Fin (m + 1)) :
    malcevSubgroup a i = Subgroup.closure {g | ∃ j : Fin m, i.val ≤ j.val ∧ g = a j} := rfl

/-- Membership characterization of `Group.malcevSubgroup`. -/
theorem mem_malcevSubgroup {m : ℕ} (a : Fin m → G) (i : Fin (m + 1)) (g : G) :
    g ∈ malcevSubgroup a i ↔
      g ∈ Subgroup.closure {h | ∃ j : Fin m, i.val ≤ j.val ∧ h = a j} := Iff.rfl

/-- Each generator `a j` with `i.val ≤ j.val` belongs to `malcevSubgroup a i`. -/
theorem a_mem_malcevSubgroup {m : ℕ} (a : Fin m → G) {i : Fin (m + 1)} {j : Fin m}
    (hij : i.val ≤ j.val) : a j ∈ malcevSubgroup a i := Subgroup.subset_closure ⟨j, hij, rfl⟩

/-- `malcevSubgroup a` is antitone on `Fin (m + 1)`. -/
theorem malcevSubgroup_antitone {m : ℕ} (a : Fin m → G) : Antitone (malcevSubgroup a) :=
  fun _ _ hik ↦ Subgroup.closure_mono fun _ ⟨j, hkj, h⟩ ↦ ⟨j, le_trans hik hkj, h⟩

/-- Consecutive step inclusion `malcevSubgroup a i.succ ≤ malcevSubgroup a i.castSucc`. -/
theorem malcevSubgroup_succ_le {m : ℕ} (a : Fin m → G) (i : Fin m) :
    malcevSubgroup a i.succ ≤ malcevSubgroup a i.castSucc :=
  malcevSubgroup_antitone a i.castSucc_le_succ

/-- The terminal trailing subgroup `malcevSubgroup a (Fin.last m)` is `⊥`. -/
@[simp] theorem malcevSubgroup_last_eq_bot {m : ℕ} (a : Fin m → G) :
    malcevSubgroup a (Fin.last m) = ⊥ := by
  have hempty : {g : G | ∃ j : Fin m, (Fin.last m).val ≤ j.val ∧ g = a j} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨j, hj, _⟩ ↦ not_le_of_gt j.isLt hj
  rw [malcevSubgroup_def, hempty, Subgroup.closure_empty]

private lemma list_ofFn_prod_mem_malcevSubgroup {m : ℕ} (a : Fin m → G) (i : Fin (m + 1))
    {x : Fin m → ℤ} (hx : ∀ j : Fin m, j.val < i.val → x j = 0) :
    malcevProd a x ∈ malcevSubgroup a i := by
  rw [malcevProd_def]; refine Subgroup.list_prod_mem _ fun g hg ↦ ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hg; by_cases hlt : j.val < i.val
  · simp [hx j hlt]
  · exact zpow_mem (a_mem_malcevSubgroup a (Nat.le_of_not_lt hlt)) (x j)

/-- When `malcevProd a` is surjective, `malcevSubgroup a 0 = ⊤`. -/
theorem malcevSubgroup_zero_eq_top {m : ℕ} {a : Fin m → G}
    (hsurj : Function.Surjective (malcevProd a)) : malcevSubgroup a 0 = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ ?_; obtain ⟨x, rfl⟩ := hsurj g
  exact list_ofFn_prod_mem_malcevSubgroup a 0 fun j hj ↦ (Nat.not_lt_zero _ hj).elim

/-- Homomorphisms map `malcevSubgroup a i` onto `malcevSubgroup (f ∘ a) i`. -/
theorem malcevSubgroup_map {m : ℕ} (f : G →* H) (a : Fin m → G) (i : Fin (m + 1)) :
    (malcevSubgroup a i).map f = malcevSubgroup (f ∘ a) i := by
  rw [malcevSubgroup_def, MonoidHom.map_closure, malcevSubgroup_def]; congr 1; ext h
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨j, hij, rfl⟩, h⟩ ↦ ⟨j, hij, h.symm⟩,
    fun ⟨j, hij, h⟩ ↦ ⟨a j, ⟨j, hij, rfl⟩, h.symm⟩⟩

/-- A tuple `a : Fin m → G` is a **Mal'cev basis** of `G` if `malcevProd a` is bijective,
every trailing subgroup `malcevSubgroup a i` is normal in `G`, and
`⁅(⊤ : Subgroup G), malcevSubgroup a i.castSucc⁆ ≤ malcevSubgroup a i.succ` for all `i : Fin m`. -/
def IsMalcevBasis {m : ℕ} (a : Fin m → G) : Prop :=
  Function.Bijective (malcevProd a) ∧ (∀ i : Fin (m + 1), (malcevSubgroup a i).Normal) ∧
    (∀ i : Fin m, ⁅(⊤ : Subgroup G), malcevSubgroup a i.castSucc⁆ ≤ malcevSubgroup a i.succ)

/-- Definitional unfolding of `Group.IsMalcevBasis`. -/
theorem isMalcevBasis_def {m : ℕ} (a : Fin m → G) : IsMalcevBasis a =
    (Function.Bijective (malcevProd a) ∧ (∀ i : Fin (m + 1), (malcevSubgroup a i).Normal) ∧
      (∀ i : Fin m, ⁅(⊤ : Subgroup G), malcevSubgroup a i.castSucc⁆ ≤ malcevSubgroup a i.succ)) :=
  rfl

/-- Characterization of `Group.IsMalcevBasis`. -/
@[simp, grind =] theorem isMalcevBasis_iff {m : ℕ} (a : Fin m → G) : IsMalcevBasis a ↔
    Function.Bijective (malcevProd a) ∧ (∀ i : Fin (m + 1), (malcevSubgroup a i).Normal) ∧
      (∀ i : Fin m, ⁅(⊤ : Subgroup G), malcevSubgroup a i.castSucc⁆ ≤ malcevSubgroup a i.succ) :=
  Iff.rfl

namespace IsMalcevBasis

variable {m : ℕ} {a : Fin m → G}

/-- The canonical product map `malcevProd a` of a Mal'cev basis is bijective. -/
theorem bijective (ha : IsMalcevBasis a) : Function.Bijective (malcevProd a) := ha.1

/-- The canonical product map `malcevProd a` of a Mal'cev basis is injective. -/
theorem injective (ha : IsMalcevBasis a) : Function.Injective (malcevProd a) := ha.1.1

/-- The canonical product map `malcevProd a` of a Mal'cev basis is surjective. -/
theorem surjective (ha : IsMalcevBasis a) : Function.Surjective (malcevProd a) := ha.1.2

/-- Each trailing subgroup `malcevSubgroup a i` of a Mal'cev basis is normal in `G`. -/
theorem normal_malcevSubgroup (ha : IsMalcevBasis a) (i : Fin (m + 1)) :
    (malcevSubgroup a i).Normal := ha.2.1 i

/-- Central step commutator inclusion
`⁅⊤, malcevSubgroup a i.castSucc⁆ ≤ malcevSubgroup a i.succ`. -/
theorem commutator_top_malcevSubgroup_le (ha : IsMalcevBasis a) (i : Fin m) :
    ⁅(⊤ : Subgroup G), malcevSubgroup a i.castSucc⁆ ≤ malcevSubgroup a i.succ := ha.2.2 i

/-- For a Mal'cev basis `a`, `malcevSubgroup a 0 = ⊤`. -/
theorem malcevSubgroup_zero_eq_top (ha : IsMalcevBasis a) : malcevSubgroup a 0 = ⊤ :=
  Group.malcevSubgroup_zero_eq_top ha.surjective

/-- Group isomorphisms transport Mal'cev bases. -/
theorem mulEquiv (ha : IsMalcevBasis a) (e : G ≃* H) : IsMalcevBasis (e ∘ a) := by
  have hsub : ∀ i, malcevSubgroup (e ∘ a) i = (malcevSubgroup a i).map e.toMonoidHom :=
    fun i ↦ (malcevSubgroup_map e.toMonoidHom a i).symm
  refine ⟨?_, fun i ↦ hsub i ▸ (ha.normal_malcevSubgroup i).map e.toMonoidHom e.surjective,
    fun i ↦ ?_⟩
  · rw [show malcevProd (e ∘ a) = e ∘ malcevProd a from
      funext fun x ↦ (malcevProd_map e.toMonoidHom a x).symm]; exact e.bijective.comp ha.bijective
  · rw [hsub i.castSucc, hsub i.succ, ← Subgroup.map_top_of_surjective e.toMonoidHom e.surjective,
      ← Subgroup.map_commutator]; exact Subgroup.map_mono (ha.commutator_top_malcevSubgroup_le i)

/-- A tuple `a : Fin m → G` is a Mal'cev basis iff `e ∘ a` is a Mal'cev basis of `H` for any
isomorphism `e : G ≃* H`. -/
theorem _root_.Group.isMalcevBasis_mulEquiv_iff (e : G ≃* H) :
    IsMalcevBasis (e ∘ a) ↔ IsMalcevBasis a :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.mulEquiv e.symm, fun h ↦ h.mulEquiv e⟩

/-- When `0 < m`, the last basis element `a ⟨m - 1, hm⟩` lies in the center of `G`. -/
theorem mem_center_last (ha : IsMalcevBasis a) (hm : 0 < m) :
    a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ ∈ Subgroup.center G := by
  let i₀ : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hcomm := ha.commutator_top_malcevSubgroup_le i₀
  rw [show i₀.succ = Fin.last m from Fin.ext (by simp [i₀]; omega),
    malcevSubgroup_last_eq_bot] at hcomm
  refine Subgroup.mem_center_iff.mpr fun g ↦ (commutatorElement_eq_one_iff_commute.mp ?_).eq
  exact Subgroup.mem_bot.mp <|
    hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (a_mem_malcevSubgroup a le_rfl))

/-- The canonical Mal'cev coordinate map `G → (Fin m → ℤ)` inverting `malcevProd a`. -/
noncomputable def coords (ha : IsMalcevBasis a) : G → (Fin m → ℤ) :=
  (Equiv.ofBijective (malcevProd a) ha.1).symm

/-- Definitional unfolding of `Group.IsMalcevBasis.coords`. -/
theorem coords_def (ha : IsMalcevBasis a) :
    ha.coords = (Equiv.ofBijective (malcevProd a) ha.1).symm := rfl

/-- Evaluating `malcevProd a` at `ha.coords g` recovers `g`. -/
@[simp] theorem malcevProd_coords (ha : IsMalcevBasis a) (g : G) :
    malcevProd a (ha.coords g) = g := (Equiv.ofBijective (malcevProd a) ha.1).apply_symm_apply g

/-- Applying `ha.coords` to `malcevProd a x` recovers `x`. -/
@[simp] theorem coords_malcevProd (ha : IsMalcevBasis a) (x : Fin m → ℤ) :
    ha.coords (malcevProd a x) = x := (Equiv.ofBijective (malcevProd a) ha.1).symm_apply_apply x

/-- The identity `1 : G` has coordinate vector `0`. -/
@[simp] theorem coords_one (ha : IsMalcevBasis a) : ha.coords 1 = 0 :=
  by rw [← malcevProd_zero_right a, ha.coords_malcevProd]

/-- The coordinate vector of `a i ^ k` has `k` at index `i` and `0` elsewhere. -/
theorem coords_zpow_apply (ha : IsMalcevBasis a) (i j : Fin m) (k : ℤ) :
    ha.coords (a i ^ k) j = if i = j then k else 0 := by
  rw [← malcevProd_single a i k, ha.coords_malcevProd]

private lemma list_ofFn_prod_mul_update {n : ℕ} (u v : Fin n → G) (i₀ : Fin n)
    (hlt : ∀ j : Fin n, j.val < i₀.val → u j = 1 ∧ v j = 1) (hi₀ : u i₀ = 1)
    (hgt : ∀ j : Fin n, i₀.val < j.val → u j = v j) :
    v i₀ * (List.ofFn u).prod = (List.ofFn v).prod := by
  induction n with | zero => exact Fin.elim0 i₀ | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ i₀ with rfl | ⟨i', rfl⟩
    · rw [hi₀, one_mul, show (fun i : Fin n ↦ u i.succ) = (fun i : Fin n ↦ v i.succ) from
        funext fun j ↦ hgt j.succ (Fin.succ_pos j)]
    · rw [(hlt 0 (Fin.succ_pos i')).1, (hlt 0 (Fin.succ_pos i')).2, one_mul, one_mul]
      exact ih (u ∘ Fin.succ) (v ∘ Fin.succ) i' (fun j hj ↦ hlt j.succ (Nat.succ_lt_succ hj))
        hi₀ (fun j hj ↦ hgt j.succ (Nat.succ_lt_succ hj))

private lemma zpow_mul_malcevProd_eq_update {a : Fin m → G} {i₀ : Fin m} {x : Fin m → ℤ}
    (hx : ∀ j : Fin m, j.val ≤ i₀.val → x j = 0) (k : ℤ) :
    a i₀ ^ k * malcevProd a x = malcevProd a (Function.update x i₀ k) := by
  rw [malcevProd_def, malcevProd_def]; simpa using list_ofFn_prod_mul_update
    (fun i : Fin m ↦ a i ^ x i) (fun i : Fin m ↦ a i ^ Function.update x i₀ k i) i₀
    (fun j hj ↦ by simp [hx j hj.le, Function.update_of_ne (Fin.ne_of_lt hj)])
    (by simp [hx i₀ le_rfl]) (fun j hj ↦ by simp [Function.update_of_ne (Fin.ne_of_gt hj)])

private lemma mem_sup_of_normal {H N : Subgroup G} [N.Normal] {g : G} (hg : g ∈ H ⊔ N) :
    ∃ u ∈ H, ∃ v ∈ N, u * v = g := by
  let q := QuotientGroup.mk' N; have hq : q g ∈ (H ⊔ N).map q := Subgroup.mem_map_of_mem q hg
  rw [Subgroup.map_sup, show N.map q = ⊥ by simp [q], sup_bot_eq] at hq
  obtain ⟨u, huH, huq⟩ := Subgroup.mem_map.mp hq
  exact ⟨u, huH, u⁻¹ * g, QuotientGroup.eq.mp huq, mul_inv_cancel_left u g⟩

/-- An element `g : G` belongs to `malcevSubgroup a i` if and only if its coordinates strictly
before `i` vanish. -/
theorem mem_malcevSubgroup_iff_forall_lt_coords_eq_zero (ha : IsMalcevBasis a)
    (i : Fin (m + 1)) (g : G) :
    g ∈ malcevSubgroup a i ↔ ∀ j : Fin m, j.val < i.val → ha.coords g j = 0 := by
  refine ⟨?_, fun h ↦ ha.malcevProd_coords g ▸ list_ofFn_prod_mem_malcevSubgroup a i h⟩
  suffices h : ∀ (d : ℕ) (i : Fin (m + 1)), m - i.val = d →
      ∀ g ∈ malcevSubgroup a i, ∀ j : Fin m, j.val < i.val → ha.coords g j = 0 from
    h (m - i.val) i rfl g
  intro d; induction d with
  | zero =>
    intro i hi g hg j _; have hi_eq : i = Fin.last m := Fin.ext (by have := i.isLt; dsimp; omega)
    rw [hi_eq, malcevSubgroup_last_eq_bot, Subgroup.mem_bot] at hg; simp [hg]
  | succ d ih =>
    intro i hi g hg j hj; let i₀ : Fin m := ⟨i.val, by omega⟩
    have hsub_le : malcevSubgroup a i ≤ Subgroup.zpowers (a i₀) ⊔ malcevSubgroup a i₀.succ := by
      rw [malcevSubgroup_def, Subgroup.closure_le]; rintro _ ⟨l, hl, rfl⟩
      rcases eq_or_lt_of_le hl with hle | hlt
      · rw [show l = i₀ from Fin.ext hle.symm]; exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
      · exact Subgroup.mem_sup_right (a_mem_malcevSubgroup a hlt)
    have : (malcevSubgroup a i₀.succ).Normal := ha.normal_malcevSubgroup i₀.succ
    obtain ⟨u, hu, v, hv, huv⟩ := mem_sup_of_normal (hsub_le hg)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
    have hv_zero := ih i₀.succ (by simp [i₀]; omega) v hv
    have hg_eq : g = malcevProd a (Function.update (ha.coords v) i₀ k) := by
      rw [← huv]; conv_lhs => rw [← ha.malcevProd_coords v]
      exact zpow_mul_malcevProd_eq_update (fun l hl ↦ hv_zero l (Nat.lt_succ_of_le hl)) k
    rw [hg_eq, ha.coords_malcevProd, Function.update_of_ne (Fin.ne_of_lt hj)]
    exact hv_zero j (Nat.lt_succ_of_lt hj)

end IsMalcevBasis
end MalcevDef

/-! ### 2. Structural Properties, Hirsch Length, Quotients, and Central Extensions -/

section TruncationHelpers

private def splitLo {m : ℕ} (k : ℕ) (x : Fin m → ℤ) : Fin m → ℤ :=
  fun j ↦ if j.val < k then x j else 0

private def splitHi {m : ℕ} (k : ℕ) (x : Fin m → ℤ) : Fin m → ℤ :=
  fun j ↦ if k ≤ j.val then x j else 0

private lemma malcevProd_split {G : Type*} [Group G] {m : ℕ} (k : ℕ) (a : Fin m → G)
    (x : Fin m → ℤ) : malcevProd a x = malcevProd a (splitLo k x) * malcevProd a (splitHi k x) := by
  induction m generalizing k with | zero => simp | succ m ih =>
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail a]; cases k with
    | zero =>
      rw [show splitLo 0 (Fin.cons (x 0) (Fin.tail x)) = 0 from funext fun j ↦ by simp [splitLo],
        show splitHi 0 (Fin.cons (x 0) (Fin.tail x)) = Fin.cons (x 0) (Fin.tail x) from
          funext fun j ↦ by simp [splitHi], malcevProd_zero_right, one_mul]
    | succ k =>
      have hlo : splitLo (k + 1) (Fin.cons (x 0) (Fin.tail x)) =
          Fin.cons (x 0) (splitLo k (Fin.tail x)) := by
        ext j; induction j using Fin.cases <;> simp [splitLo]
      have hhi : splitHi (k + 1) (Fin.cons (x 0) (Fin.tail x)) =
          Fin.cons 0 (splitHi k (Fin.tail x)) := by
        ext j; induction j using Fin.cases <;> simp [splitHi]
      rw [hlo, hhi, malcevProd_cons, malcevProd_cons, malcevProd_cons, zpow_zero, one_mul,
        ih k (Fin.tail a) (Fin.tail x), mul_assoc]

private lemma malcevProd_split_coords {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}
    (ha : IsMalcevBasis a) (k : ℕ) (x : Fin m → ℤ) {r : G}
    (hr : ∀ j : Fin m, j.val < k → ha.coords r j = 0) :
    ∀ j : Fin m, j.val < k → ha.coords (malcevProd a (splitLo k x) * r) j = x j := by
  let y : Fin m → ℤ := fun j ↦ if j.val < k then x j else ha.coords r j
  have hlo : splitLo k y = splitLo k x := by
    ext j; by_cases hj : j.val < k <;> simp [splitLo, y, hj]
  have hhi : splitHi k y = ha.coords r := by
    ext j; by_cases hj : k ≤ j.val
    · simp [splitHi, y, hj, Nat.not_lt.mpr hj]
    · simp [splitHi, hj, hr j (Nat.lt_of_not_le hj)]
  have hprod : malcevProd a (splitLo k x) * r = malcevProd a y := by
    conv_lhs => rw [← ha.malcevProd_coords r, ← hlo, ← hhi, ← malcevProd_split k a y]
  intro j hj; rw [hprod, ha.coords_malcevProd]; simp [y, hj]

private lemma splitHi_mem_malcevSubgroup {G : Type*} [Group G] {m : ℕ} (a : Fin m → G)
    (i : Fin (m + 1)) (x : Fin m → ℤ) : malcevProd a (splitHi i.val x) ∈ malcevSubgroup a i :=
  list_ofFn_prod_mem_malcevSubgroup a i fun j hj ↦ by simp [splitHi, Nat.not_le.mpr hj]

private lemma qN_splitHi {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}
    (ha : IsMalcevBasis a) (i : Fin m) (x : Fin m → ℤ) :
    have : (malcevSubgroup a i.succ).Normal := ha.normal_malcevSubgroup i.succ
    QuotientGroup.mk' (malcevSubgroup a i.succ) (malcevProd a (splitHi i.val x)) =
      QuotientGroup.mk' (malcevSubgroup a i.succ) (a i ^ x i) := by
  have : (malcevSubgroup a i.succ).Normal := ha.normal_malcevSubgroup i.succ
  have hdiff : (a i ^ x i)⁻¹ * malcevProd a (splitHi i.val x) ∈ malcevSubgroup a i.succ := by
    have hfac := malcevProd_split (i.val + 1) a (splitHi i.val x)
    have hlo_i : splitLo (i.val + 1) (splitHi i.val x) = fun j ↦ if i = j then x i else 0 := by
      ext j; by_cases hij : i = j
      · subst hij; simp [splitLo, splitHi]
      · by_cases h1 : j.val < i.val + 1
        · have h2 : ¬ i.val ≤ j.val := fun h2 ↦ hij (Fin.ext (by omega))
          simp [splitLo, splitHi, hij, h1, h2]
        · simp [splitLo, hij, h1]
    rw [hlo_i, malcevProd_single] at hfac; rw [inv_mul_eq_of_eq_mul hfac]
    exact splitHi_mem_malcevSubgroup a i.succ (splitHi i.val x)
  exact (QuotientGroup.eq.mpr hdiff).symm

private lemma coords_eq_add_of_qK_qN {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}
    (ha : IsMalcevBasis a) (i : Fin m) {g w : G} (c : ℤ)
    (hgw_K : w⁻¹ * g ∈ malcevSubgroup a i.castSucc)
    (hgw_N : have : (malcevSubgroup a i.succ).Normal := ha.normal_malcevSubgroup i.succ
      QuotientGroup.mk' (malcevSubgroup a i.succ) g =
        QuotientGroup.mk' (malcevSubgroup a i.succ) w *
          QuotientGroup.mk' (malcevSubgroup a i.succ) (a i ^ c)) :
    (∀ j : Fin m, j.val < i.val → ha.coords g j = ha.coords w j) ∧
      ha.coords g i = c + ha.coords w i := by
  have hlo : ∀ j : Fin m, j.val < i.val → ha.coords g j = ha.coords w j := by
    have hw_split : g = malcevProd a (splitLo i.val (ha.coords w)) *
        (malcevProd a (splitHi i.val (ha.coords w)) * (w⁻¹ * g)) := by
      rw [← mul_assoc, ← malcevProd_split i.val a (ha.coords w), ha.malcevProd_coords,
        mul_inv_cancel_left]
    have hr_zero := (ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero i.castSucc _).mp
      (mul_mem (splitHi_mem_malcevSubgroup a i.castSucc (ha.coords w)) hgw_K)
    exact fun j hj ↦ hw_split ▸ malcevProd_split_coords ha i.val (ha.coords w) hr_zero j hj
  refine ⟨hlo, ?_⟩; have : (malcevSubgroup a i.succ).Normal := ha.normal_malcevSubgroup i.succ
  let qN := QuotientGroup.mk' (malcevSubgroup a i.succ)
  have hqN_coord : ∀ z : G, qN z = qN (malcevProd a (splitLo i.val (ha.coords z))) *
      qN (a i ^ ha.coords z i) := fun z ↦ by
    conv_lhs => rw [← ha.malcevProd_coords z, malcevProd_split i.val a (ha.coords z)]
    rw [map_mul, qN_splitHi ha i (ha.coords z)]
  have hprefix : malcevProd a (splitLo i.val (ha.coords g)) =
      malcevProd a (splitLo i.val (ha.coords w)) := by
    congr 1; ext j; by_cases hj : j.val < i.val <;> simp [splitLo, hj, hlo j]
  change qN g = qN w * qN (a i ^ c) at hgw_N
  rw [hqN_coord g, hqN_coord w, hprefix, mul_assoc] at hgw_N
  conv_rhs at hgw_N => rw [← map_mul, ← zpow_add]
  have hmemN : (a i ^ (ha.coords w i + c))⁻¹ * (a i ^ ha.coords g i) ∈
      malcevSubgroup a i.succ := QuotientGroup.eq.mp (mul_left_cancel hgw_N).symm
  rw [← zpow_neg, ← zpow_add, ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero] at hmemN
  have hi0 := hmemN i i.castSucc_lt_succ
  simp only [ha.coords_zpow_apply, ↓reduceIte] at hi0; linarith

private lemma coords_mul_eq_add_trunc {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}
    (ha : IsMalcevBasis a) (i : Fin m) (u v : Fin m → ℤ) :
    ha.coords (malcevProd a u * malcevProd a v) i = u i + v i +
      ha.coords (malcevProd a (splitLo i.val u) * malcevProd a (splitLo i.val v)) i := by
  have : (malcevSubgroup a i.castSucc).Normal := ha.normal_malcevSubgroup i.castSucc
  have : (malcevSubgroup a i.succ).Normal := ha.normal_malcevSubgroup i.succ
  let qK := QuotientGroup.mk' (malcevSubgroup a i.castSucc)
  let qN := QuotientGroup.mk' (malcevSubgroup a i.succ)
  let w := malcevProd a (splitLo i.val u) * malcevProd a (splitLo i.val v)
  have h_K : ∀ z : Fin m → ℤ, qK (malcevProd a z) = qK (malcevProd a (splitLo i.val z)) := by
    intro z; have hhi : qK (malcevProd a (splitHi i.val z)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (splitHi_mem_malcevSubgroup a i.castSucc z)
    rw [malcevProd_split i.val a z, map_mul, hhi, mul_one]
  have hgw_K : w⁻¹ * (malcevProd a u * malcevProd a v) ∈ malcevSubgroup a i.castSucc :=
    QuotientGroup.eq.mp (show qK (malcevProd a (splitLo i.val u) * malcevProd a (splitLo i.val v)) =
      qK (malcevProd a u * malcevProd a v) by rw [map_mul, map_mul, h_K u, h_K v])
  have hai_comm : ∀ x : G, Commute (qN (a i)) (qN x) := fun x ↦ by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement, ← MonoidHom.mem_ker,
      QuotientGroup.ker_mk', ← commutatorElement_inv]
    exact inv_mem (ha.commutator_top_malcevSubgroup_le i
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (a_mem_malcevSubgroup a le_rfl)))
  have hgw_N : qN (malcevProd a u * malcevProd a v) = qN w * qN (a i ^ (u i + v i)) := by
    rw [map_mul, malcevProd_split i.val a u, malcevProd_split i.val a v, map_mul, map_mul,
      qN_splitHi ha i u, qN_splitHi ha i v, map_zpow]
    simp only [w, map_mul, map_zpow, zpow_add, mul_assoc]; congr 1
    rw [← mul_assoc (qN (a i) ^ u i), ((hai_comm _).zpow_left _).eq, mul_assoc]
  exact (coords_eq_add_of_qK_qN ha i (u i + v i) hgw_K hgw_N).2

end TruncationHelpers

namespace IsMalcevBasis

section Structural

variable {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}

/-- Every group admitting a Mal'cev basis is nilpotent (of class at most `m`). -/
theorem isNilpotent (ha : IsMalcevBasis a) : Group.IsNilpotent G := by
  have hlcs : ∀ i : ℕ, (hi : i ≤ m) →
      (⊤ : Subgroup G).lowerCentralSeries i ≤ malcevSubgroup a ⟨i, Nat.lt_succ_of_le hi⟩ := by
    intro i; induction i with
    | zero => intro _; rw [Subgroup.lowerCentralSeries_zero]; exact ha.malcevSubgroup_zero_eq_top.ge
    | succ i ih =>
      intro hi; rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
      exact (Subgroup.commutator_mono le_rfl (ih (Nat.le_of_succ_le hi))).trans
        (ha.commutator_top_malcevSubgroup_le ⟨i, hi⟩)
  exact Subgroup.nilpotent_iff_lowerCentralSeries.mpr
    ⟨m, le_bot_iff.mp ((hlcs m le_rfl).trans (malcevSubgroup_last_eq_bot a).le)⟩

/-- Every group admitting a Mal'cev basis is finitely generated. -/
theorem fg (ha : IsMalcevBasis a) : Group.FG G := by
  refine Group.fg_iff.mpr ⟨Set.range a, ?_, Set.finite_range a⟩
  rw [← ha.malcevSubgroup_zero_eq_top, malcevSubgroup_def]
  congr 1; ext g; simp only [Set.mem_ofPred_eq, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.zero_le,
    true_and, Set.mem_range]; exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩, fun ⟨j, hj⟩ ↦ ⟨j, hj.symm⟩⟩

/-- Multiplication inside `malcevSubgroup a i.castSucc` is additive in the `i`-th coordinate. -/
theorem coords_mul_eq_add_of_mem_malcevSubgroup (ha : IsMalcevBasis a) (i : Fin m)
    {g₁ g₂ : G} (hg₁ : g₁ ∈ malcevSubgroup a i.castSucc)
    (hg₂ : g₂ ∈ malcevSubgroup a i.castSucc) :
    ha.coords (g₁ * g₂) i = ha.coords g₁ i + ha.coords g₂ i := by
  have h0 : ∀ g ∈ malcevSubgroup a i.castSucc, splitLo i.val (ha.coords g) = 0 := fun g hg ↦ by
    ext j; by_cases hj : j.val < i.val
    · simp [splitLo, hj,
        (ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero i.castSucc g).mp hg j hj]
    · simp [splitLo, hj]
  simpa [h0 g₁ hg₁, h0 g₂ hg₂] using coords_mul_eq_add_trunc ha i (ha.coords g₁) (ha.coords g₂)

/-- Every group admitting a Mal'cev basis is torsion-free (`IsMulTorsionFree G`). -/
theorem isMulTorsionFree (ha : IsMalcevBasis a) : IsMulTorsionFree G := by
  rw [Group.isMulTorsionFree_iff_pow_eq_one]; intro n hn g hgn
  have hmem : ∀ i : ℕ, (hi : i ≤ m) → g ∈ malcevSubgroup a ⟨i, Nat.lt_succ_of_le hi⟩ := by
    intro i; induction i with
    | zero => intro _; exact ha.malcevSubgroup_zero_eq_top ▸ Subgroup.mem_top g
    | succ i ih =>
      intro hi; let i₀ : Fin m := ⟨i, hi⟩
      have hgi : g ∈ malcevSubgroup a i₀.castSucc := ih (Nat.le_of_succ_le hi)
      rw [ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero]; intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjlt | rfl
      · exact (ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero i₀.castSucc g).mp hgi j hjlt
      · have hpow_coord : ∀ k : ℕ, ha.coords (g ^ k) j = (k : ℤ) * ha.coords g j := fun k ↦ by
          induction k with | zero => simp | succ k ihk =>
            rw [pow_succ, ha.coords_mul_eq_add_of_mem_malcevSubgroup j (pow_mem hgi k) hgi, ihk,
              Nat.cast_succ, add_mul, one_mul]
        have hn_eq : (n : ℤ) * ha.coords g j = 0 := by
          rw [← hpow_coord n, hgn, ha.coords_one, Pi.zero_apply]
        exact (mul_eq_zero.mp hn_eq).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
  have hbot : g ∈ malcevSubgroup a (Fin.last m) := hmem m le_rfl
  rwa [malcevSubgroup_last_eq_bot, Subgroup.mem_bot] at hbot

/-- The Hirsch length of a group with a Mal'cev basis of length `m` is `m`. -/
theorem hirschLength_eq (ha : IsMalcevBasis a) : Group.hirschLength G = m := by
  let S : Fin (m + 1) → Subgroup G := fun j ↦ malcevSubgroup a ⟨m - j.val, by omega⟩
  have hS_bot : S 0 = ⊥ :=
    (congrArg (malcevSubgroup a) (Fin.ext (Nat.sub_zero m))).trans (malcevSubgroup_last_eq_bot a)
  have hS_top : S (Fin.last m) = ⊤ :=
    (congrArg (malcevSubgroup a) (Fin.ext (Nat.sub_self m))).trans ha.malcevSubgroup_zero_eq_top
  have hS_le : ∀ j : Fin m, S j.castSucc ≤ S j.succ := fun j ↦
    malcevSubgroup_antitone a (Nat.sub_le_sub_left j.castSucc_le_succ m)
  have hfactor : ∀ j : Fin m, ∃ hN : ((S j.castSucc).subgroupOf (S j.succ)).Normal,
      have : ((S j.castSucc).subgroupOf (S j.succ)).Normal := hN
      Nonempty ((↥(S j.succ) ⧸ (S j.castSucc).subgroupOf (S j.succ)) ≃* Multiplicative ℤ) := by
    intro j; let i : Fin m := ⟨m - 1 - j.val, by omega⟩
    have hS_succ : S j.succ = malcevSubgroup a i.castSucc :=
      congrArg (malcevSubgroup a) (Fin.ext (by simp [i]; omega))
    have hS_cast : S j.castSucc = malcevSubgroup a i.succ :=
      congrArg (malcevSubgroup a) (Fin.ext (by simp [i]; omega))
    have : (S j.castSucc).Normal := hS_cast ▸ ha.normal_malcevSubgroup i.succ
    refine ⟨inferInstance, ?_⟩; let φ : ↥(S j.succ) →* Multiplicative ℤ :=
      { toFun := fun x ↦ Multiplicative.ofAdd (ha.coords x.val i), map_one' := by simp
        map_mul' := fun x y ↦ Multiplicative.toAdd.injective <|
          ha.coords_mul_eq_add_of_mem_malcevSubgroup i (hS_succ ▸ x.property)
              (hS_succ ▸ y.property) }
    have hφ_surj : Function.Surjective φ := fun z ↦
      ⟨⟨a i ^ Multiplicative.toAdd z, hS_succ ▸ zpow_mem (a_mem_malcevSubgroup a le_rfl) _⟩,
        by simp [φ, ha.coords_zpow_apply]⟩
    have hker : φ.ker = (S j.castSucc).subgroupOf (S j.succ) := by
      ext x; simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, hS_cast,
        ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero, φ]
      refine ⟨fun hx l hl ↦ ?_, fun hx ↦ congrArg Multiplicative.ofAdd (hx i i.castSucc_lt_succ)⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt | heq
      · exact (ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero i.castSucc x.val).mp
          (hS_succ ▸ x.property) l hlt
      · rw [show l = i from Fin.ext heq]; exact Multiplicative.ofAdd.injective hx
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)⟩
  have hS : Subgroup.IsPolycyclicSeries S := Subgroup.isPolycyclicSeries_iff.mpr
    ⟨hS_bot, hS_top, hS_le, fun j ↦ let ⟨hN, ⟨e⟩⟩ := hfactor j; ⟨hN, e.isCyclic.mpr inferInstance⟩⟩
  rw [← hS.hirschLength_eq, Subgroup.SubnormalSeries.hirschLength_def]
  have hfilt : ∀ j : Fin hS.toSubnormalSeries.length, Infinite (hS.toSubnormalSeries.Factor j) := by
    intro j; obtain ⟨hN, ⟨e⟩⟩ := hfactor j
    exact (@QuotientGroup.equivQuotientSubgroupOfOfEq _ _ _ _ _ _
      hN (hS.toSubnormalSeries.step j).normal_subgroupOf rfl rfl).toEquiv.infinite_iff.mp
      (e.toEquiv.infinite_iff.mpr inferInstance)
  rw [(@Finset.filter_eq_self _ _ (Classical.decPred _) Finset.univ).mpr fun j _ ↦ hfilt j,
    Finset.card_univ, Fintype.card_fin]; rfl

/-- The canonical homomorphism `G →* Multiplicative ℤ` projecting onto the `0`-th coordinate. -/
noncomputable def canonicalHom (ha : IsMalcevBasis a) (hm : 0 < m) : G →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (ha.coords g ⟨0, hm⟩)
  map_one' := by rw [ha.coords_one]; rfl
  map_mul' g₁ g₂ := Multiplicative.toAdd.injective <|
    ha.coords_mul_eq_add_of_mem_malcevSubgroup ⟨0, hm⟩
      (ha.malcevSubgroup_zero_eq_top ▸ Subgroup.mem_top g₁)
      (ha.malcevSubgroup_zero_eq_top ▸ Subgroup.mem_top g₂)

/-- Evaluation formula for `IsMalcevBasis.canonicalHom`. -/
@[simp] theorem canonicalHom_apply (ha : IsMalcevBasis a) (hm : 0 < m) (g : G) :
    ha.canonicalHom hm g = Multiplicative.ofAdd (ha.coords g ⟨0, hm⟩) := rfl

/-- `ha.canonicalHom hm` sends `a ⟨0, hm⟩` to `Multiplicative.ofAdd 1`. -/
theorem canonicalHom_a_zero (ha : IsMalcevBasis a) (hm : 0 < m) :
    ha.canonicalHom hm (a ⟨0, hm⟩) = Multiplicative.ofAdd 1 := by
  rw [canonicalHom_apply]; congr 1; simpa using ha.coords_zpow_apply ⟨0, hm⟩ ⟨0, hm⟩ 1

/-- `ha.canonicalHom hm` kills all basis elements `a j` with `0 < j.val`. -/
theorem canonicalHom_a_pos (ha : IsMalcevBasis a) (hm : 0 < m) {j : Fin m} (hj : 0 < j.val) :
    ha.canonicalHom hm (a j) = 1 := by
  have hne : j ≠ ⟨0, hm⟩ := fun h ↦ by simp [h] at hj
  rw [canonicalHom_apply, ← zpow_one (a j), ha.coords_zpow_apply j ⟨0, hm⟩ 1]; simp [hne]

/-- The kernel of `ha.canonicalHom hm` is `malcevSubgroup a ⟨1, Nat.succ_lt_succ hm⟩`. -/
theorem ker_canonicalHom_eq_malcevSubgroup_one (ha : IsMalcevBasis a) (hm : 0 < m) :
    (ha.canonicalHom hm).ker = malcevSubgroup a ⟨1, Nat.succ_lt_succ hm⟩ := by
  ext g
  rw [MonoidHom.mem_ker, canonicalHom_apply, ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero]
  refine ⟨fun hg j hj ↦ ?_, fun h ↦ congrArg Multiplicative.ofAdd (h ⟨0, hm⟩ Nat.zero_lt_one)⟩
  rw [show j = ⟨0, hm⟩ from Fin.ext (Nat.lt_one_iff.mp hj)]; exact Multiplicative.ofAdd.injective hg

end Structural

section QuotientAndLift

variable {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}

private lemma malcevSubgroup_last_castSucc (a : Fin m → G) (hm : 0 < m) :
    malcevSubgroup a ⟨m - 1, Nat.lt_succ_of_le (Nat.sub_le m 1)⟩ =
      Subgroup.zpowers (a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) := by
  rw [malcevSubgroup_def, Subgroup.zpowers_eq_closure]; congr 1; ext g
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨j, hj, h⟩ ↦ h ▸ congrArg a (Fin.ext (by have := j.isLt; dsimp; omega)),
    by rintro rfl; exact ⟨⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, le_rfl, rfl⟩⟩

/-- The cyclic subgroup generated by the last Mal'cev basis element is normal in `G`. -/
theorem normal_zpowers_last (ha : IsMalcevBasis a) (hm : 0 < m) :
    (Subgroup.zpowers (a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le_of_mem (ha.mem_center_last hm))

private lemma list_ofFn_prod_cast_prefix {n : ℕ} (hm : 0 < n) (v : Fin n → G) : (List.ofFn v).prod =
    (List.ofFn fun i : Fin (n - 1) ↦ v (i.castLE (Nat.sub_le n 1))).prod *
      v ⟨n - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
  rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨k, rfl⟩
  rw [List.ofFn_succ', List.prod_concat]; rfl

/-- Quotienting `G` by the central cyclic subgroup generated by the last Mal'cev basis element
yields a Mal'cev basis of length `m - 1`. -/
theorem quotientLast (ha : IsMalcevBasis a) (hm : 0 < m) :
    let N := Subgroup.zpowers (a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)
    have : N.Normal := ha.normal_zpowers_last hm
    IsMalcevBasis (fun i : Fin (m - 1) ↦ QuotientGroup.mk' N (a (i.castLE (Nat.sub_le m 1)))) := by
  intro N hN; let q := QuotientGroup.mk' N; let ilast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  let b : Fin (m - 1) → G ⧸ N := fun i ↦ q (a (i.castLE (Nat.sub_le m 1)))
  let liftVec : (Fin (m - 1) → ℤ) → (Fin m → ℤ) := fun y j ↦
    if h : j.val < m - 1 then y ⟨j.val, h⟩ else 0
  have hnot : ¬ ilast.val < m - 1 := by simp [ilast]
  have hprod_eq : ∀ (y : Fin (m - 1) → ℤ) (k : ℤ),
      malcevProd a (Function.update (liftVec y) ilast k) =
        malcevProd a (liftVec y) * a ilast ^ k := fun y k ↦ by
    rw [malcevProd_def, malcevProd_def, list_ofFn_prod_cast_prefix hm,
      list_ofFn_prod_cast_prefix hm,
      show (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) = ilast from rfl,
      Function.update_self, show liftVec y ilast = 0 by simp [liftVec, hnot], zpow_zero, mul_one]
    congr 1; exact congrArg (List.prod ∘ List.ofFn)
      (funext fun i ↦ by rw [Function.update_of_ne (Fin.ne_of_lt i.isLt)])
  have hprod_lift : ∀ y : Fin (m - 1) → ℤ,
      malcevProd b y = q (malcevProd a (liftVec y)) := fun y ↦ by
    rw [malcevProd_map, malcevProd_def, malcevProd_def, list_ofFn_prod_cast_prefix hm]
    rw [show (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) = ilast from rfl,
      show (q ∘ a) ilast ^ liftVec y ilast = 1 by simp [liftVec, hnot], mul_one]
    exact congrArg (List.prod ∘ List.ofFn) (funext fun i ↦ by simp [b, liftVec, i.isLt])
  have hbij : Function.Bijective (malcevProd b) := by
    refine ⟨fun y₁ y₂ heq ↦ ?_, fun x ↦ ?_⟩
    · rw [hprod_lift y₁, hprod_lift y₂] at heq
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.eq.mp heq.symm)
      have hinj := ha.injective (show malcevProd a (liftVec y₁) =
          malcevProd a (Function.update (liftVec y₂) ilast k) by
        rw [hprod_eq, show a ilast ^ k = (malcevProd a (liftVec y₂))⁻¹ * malcevProd a (liftVec y₁)
          from hk, mul_inv_cancel_left])
      ext i; have hev := congrFun hinj (i.castLE (Nat.sub_le m 1))
      rw [Function.update_of_ne (Fin.ne_of_lt i.isLt)] at hev; simpa [liftVec, i.isLt] using hev
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
      let y : Fin (m - 1) → ℤ := fun i ↦ ha.coords g (i.castLE (Nat.sub_le m 1))
      refine ⟨y, ?_⟩; rw [hprod_lift y]
      have hg_fac : g = malcevProd a (liftVec y) * a ilast ^ ha.coords g ilast := by
        rw [← hprod_eq]; conv_lhs => rw [← ha.malcevProd_coords g]
        congr 1; ext j; by_cases hj : j.val < m - 1
        · rw [Function.update_of_ne (Fin.ne_of_lt hj)]; simp [liftVec, y, hj]
        · rw [show j = ilast from Fin.ext (by have := j.isLt; simp [ilast]; omega),
            Function.update_self]
      exact QuotientGroup.eq.mpr
        (inv_mul_eq_of_eq_mul hg_fac ▸ Subgroup.zpow_mem_zpowers (a ilast) _)
  have hsub_map : ∀ j : Fin m, malcevSubgroup b (j.cast (Nat.sub_add_cancel hm).symm) =
      (malcevSubgroup a (j.castLE (Nat.le_succ m))).map q := by
    intro j; apply le_antisymm
    · rw [malcevSubgroup_def, Subgroup.closure_le]
      exact fun _ ⟨k, hk, h⟩ ↦ h ▸ Subgroup.mem_map_of_mem q (a_mem_malcevSubgroup a hk)
    · rw [Subgroup.map_le_iff_le_comap, malcevSubgroup_def, Subgroup.closure_le]
      rintro _ ⟨k, hk, rfl⟩; by_cases hkm : k.val < m - 1
      · exact a_mem_malcevSubgroup b (j := ⟨k.val, hkm⟩) hk
      · rw [show k = ilast from Fin.ext (by have := k.isLt; simp [ilast]; omega)]
        change q (a ilast) ∈ malcevSubgroup b (j.cast (Nat.sub_add_cancel hm).symm)
        rw [show q (a ilast) = 1 from (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)]
        exact Subgroup.one_mem _
  refine ⟨hbij, fun j ↦ ?_, fun j ↦ ?_⟩
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.isLt) with hj_last | hj_lt
    · rw [show j = Fin.last (m - 1) from Fin.ext hj_last, malcevSubgroup_last_eq_bot]
      infer_instance
    · have hj_m : j.val < m := Nat.lt_of_lt_of_le hj_lt (Nat.sub_le m 1)
      rw [show j = ((⟨j.val, hj_m⟩ : Fin m).cast (Nat.sub_add_cancel hm).symm) from Fin.ext rfl,
        hsub_map ⟨j.val, hj_m⟩]
      exact (ha.normal_malcevSubgroup _).map q (QuotientGroup.mk'_surjective N)
  · let j₀ : Fin m := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m 1)⟩
    rw [show j.castSucc = j₀.cast (Nat.sub_add_cancel hm).symm from Fin.ext rfl, hsub_map j₀,
      ← Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N),
      ← Subgroup.map_commutator]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ j.succ.isLt) with hj_last | hj_lt
    · rw [show j.succ = Fin.last (m - 1) from Fin.ext hj_last, malcevSubgroup_last_eq_bot,
        Subgroup.map_le_iff_le_comap, MonoidHom.comap_bot, QuotientGroup.ker_mk']
      have hcomm₀ := ha.commutator_top_malcevSubgroup_le j₀
      rwa [show j₀.succ = ⟨m - 1, Nat.lt_succ_of_le (Nat.sub_le m 1)⟩ from
        Fin.ext (by simp [j₀]; change j.val + 1 = m - 1 at hj_last; omega),
        malcevSubgroup_last_castSucc a hm] at hcomm₀
    · have hj_m : j.val + 1 < m := Nat.lt_of_lt_of_le hj_lt (Nat.sub_le m 1)
      rw [show j.succ = ((⟨j.val + 1, hj_m⟩ : Fin m).cast (Nat.sub_add_cancel hm).symm) from
        Fin.ext rfl, hsub_map ⟨j.val + 1, hj_m⟩]
      exact Subgroup.map_mono (ha.commutator_top_malcevSubgroup_le j₀)

/-- For `2 ≤ m`, the canonical homomorphism of the quotient Mal'cev basis `ha.quotientLast`
composed with the quotient map equals `ha.canonicalHom`. -/
theorem quotientLast_canonicalHom (ha : IsMalcevBasis a) (hm : 2 ≤ m) :
    let hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide : 0 < 2) hm
    let N := Subgroup.zpowers (a ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩)
    have : N.Normal := ha.normal_zpowers_last hm0
    ((ha.quotientLast hm0).canonicalHom (Nat.sub_pos_of_lt hm)).comp (QuotientGroup.mk' N) =
      ha.canonicalHom hm0 := by
  intro hm0 N hN; let q := QuotientGroup.mk' N
  let b : Fin (m - 1) → G ⧸ N := fun i ↦ q (a (i.castLE (Nat.sub_le m 1)))
  let y : G → Fin (m - 1) → ℤ := fun g i ↦ ha.coords g (i.castLE (Nat.sub_le m 1))
  ext g; simp only [MonoidHom.comp_apply, canonicalHom_apply]; congr 1
  have hq_eq : q g = malcevProd b (y g) := by
    conv_lhs => rw [← ha.malcevProd_coords g]
    rw [malcevProd_map, malcevProd_def, malcevProd_def, list_ofFn_prod_cast_prefix hm0,
      show (⇑q ∘ a) ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ ^
        ha.coords g ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ = 1 from
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.zpow_mem_zpowers _ _), mul_one]; rfl
  rw [hq_eq, (ha.quotientLast hm0).coords_malcevProd]; rfl

/-- Lifting a Mal'cev basis along a central `ℤ`-extension `1 → ℤ → E → G → 1` by adjoining
the image of `1 ∈ ℤ` at the end yields a Mal'cev basis of `E`. -/
theorem centralExtensionLift {E : Type*} [Group E] (ha : IsMalcevBasis a)
    (p : E →* G) (i : Multiplicative ℤ →* E) (hi : Function.Injective i)
    (hker : i.range = p.ker) (hcenter : i.range ≤ Subgroup.center E)
    (b : Fin m → E) (hb : ∀ j : Fin m, p (b j) = a j) :
    IsMalcevBasis (Fin.snoc b (i (Multiplicative.ofAdd 1))) := by
  let z : E := i (Multiplicative.ofAdd 1); let b' : Fin (m + 1) → E := Fin.snoc b z
  have hz_pow : ∀ k : ℤ, z ^ k = i (Multiplicative.ofAdd k) := fun k ↦ by
    rw [← map_zpow]; congr 1; exact Multiplicative.toAdd.injective (by simp)
  have hpz : p z = 1 := MonoidHom.mem_ker.mp (hker ▸ ⟨Multiplicative.ofAdd 1, rfl⟩)
  have hp_snoc : ∀ (x : Fin m → ℤ) (k : ℤ), p (malcevProd b' (Fin.snoc x k)) = malcevProd a x := by
    intro x k; rw [malcevProd_snoc, map_mul, map_zpow, hpz, one_zpow, mul_one, malcevProd_map]
    simp [Function.comp_def, hb]
  have hdiff_mem : ∀ e : E, ∃ k : ℤ, e = malcevProd b (ha.coords (p e)) * z ^ k := fun e ↦ by
    have hp_diff : p ((malcevProd b (ha.coords (p e)))⁻¹ * e) = 1 := by
      rw [map_mul, map_inv, malcevProd_map, show p ∘ b = a from funext hb,
        ha.malcevProd_coords, inv_mul_cancel]
    obtain ⟨u, hu⟩ := hker.symm ▸ MonoidHom.mem_ker.mpr hp_diff
    exact ⟨Multiplicative.toAdd u, by
      rw [hz_pow, show Multiplicative.ofAdd (Multiplicative.toAdd u) = u from rfl, hu,
        mul_inv_cancel_left]⟩
  have hbij : Function.Bijective (malcevProd b') := by
    refine ⟨fun y₁ y₂ heq ↦ ?_, fun e ↦ ?_⟩
    · rw [← Fin.snoc_init_self y₁, ← Fin.snoc_init_self y₂] at heq ⊢
      have hinit : Fin.init y₁ = Fin.init y₂ :=
        ha.injective (by have hp_eq := congrArg p heq; rwa [hp_snoc, hp_snoc] at hp_eq)
      rw [malcevProd_snoc, malcevProd_snoc, hinit] at heq
      have hzk := mul_left_cancel heq; rw [hz_pow, hz_pow] at hzk
      rw [hinit, Multiplicative.ofAdd.injective (hi hzk)]
    · obtain ⟨k, hk⟩ := hdiff_mem e
      exact ⟨Fin.snoc (ha.coords (p e)) k, by rw [malcevProd_snoc, ← hk]⟩
  have hsub_comap : ∀ j : Fin (m + 1),
      malcevSubgroup b' j.castSucc = (malcevSubgroup a j).comap p := by
    intro j; apply le_antisymm
    · rw [malcevSubgroup_def, Subgroup.closure_le]; rintro _ ⟨k, hk, rfl⟩
      change p (b' k) ∈ malcevSubgroup a j; induction k using Fin.lastCases with
      | last => simp [b', hpz]
      | cast k₀ => simpa [b', hb k₀] using a_mem_malcevSubgroup a hk
    · intro e he; rw [Subgroup.mem_comap, ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero] at he
      obtain ⟨k, he_eq⟩ := hdiff_mem e; rw [he_eq]
      have hprod_mem : malcevProd b (ha.coords (p e)) ∈ malcevSubgroup b' j.castSucc := by
        rw [show malcevProd b (ha.coords (p e)) = malcevProd b' (Fin.snoc (ha.coords (p e)) 0) by
          simp [b']]; refine list_ofFn_prod_mem_malcevSubgroup b' j.castSucc fun l hl ↦ ?_
        induction l using Fin.lastCases with | last => simp | cast l₀ => simpa using he l₀ hl
      have hz_mem : z ∈ malcevSubgroup b' j.castSucc := by
        have hmem := a_mem_malcevSubgroup b' (i := j.castSucc) (j := Fin.last m)
          (Nat.le_of_lt_succ j.isLt); simpa [b', Fin.snoc_last] using hmem
      exact mul_mem hprod_mem (zpow_mem hz_mem k)
  refine ⟨hbij, fun j ↦ ?_, fun j ↦ ?_⟩
  · induction j using Fin.lastCases with
    | last => rw [malcevSubgroup_last_eq_bot]; infer_instance
    | cast j₀ => rw [hsub_comap j₀]; exact (ha.normal_malcevSubgroup j₀).comap p
  · induction j using Fin.lastCases with
    | last =>
      rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, malcevSubgroup_last_eq_bot,
        le_bot_iff, Subgroup.commutator_eq_bot_iff_le_centralizer]; intro g _ e he
      rw [hsub_comap (Fin.last m), malcevSubgroup_last_eq_bot, MonoidHom.comap_bot, ← hker] at he
      exact (Subgroup.mem_center_iff.mp (hcenter he) g).symm
    | cast j₀ =>
      rw [hsub_comap j₀.castSucc, show j₀.castSucc.succ = j₀.succ.castSucc from rfl,
        hsub_comap j₀.succ, Subgroup.commutator_le]
      intro g _ e he; rw [Subgroup.mem_comap, map_commutatorElement]
      exact ha.commutator_top_malcevSubgroup_le j₀
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top (p g)) he)

end QuotientAndLift

end IsMalcevBasis

/-! ### 3. Existence for Finitely Generated Torsion-Free Nilpotent Groups -/

section Existence

open scoped IsMulCommutative in
/-- Every finitely generated torsion-free nilpotent group admits a Mal'cev basis. -/
theorem exists_isMalcevBasis_of_fg_isNilpotent_isMulTorsionFree (G : Type*) [Group G]
    [Group.FG G] [Group.IsNilpotent G] [IsMulTorsionFree G] :
    ∃ (m : ℕ) (a : Fin m → G), IsMalcevBasis a := by
  suffices h : ∀ (n : ℕ) (H : Type _) [Group H] [Group.FG H] [Group.IsNilpotent H]
      [IsMulTorsionFree H], Group.hirschLength H = n →
      ∃ (m : ℕ) (a : Fin m → H), IsMalcevBasis a from h (Group.hirschLength G) G rfl
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro H _ _ _ _ _; by_cases hnt : Nontrivial H
    · let Z := Subgroup.center H
      have : Group.IsPolycyclic H := Group.IsPolycyclic.of_fg_isNilpotent
      obtain ⟨S, hS_gen, hS_fin⟩ := Group.fg_iff.mp ((Group.fg_iff_subgroup_fg Z).mpr
        (Subgroup.wellFoundedGT_iff_forall_fg.mp inferInstance Z))
      have : IsMulTorsionFree ↥Z := Z.subtype_injective.isMulTorsionFree Z.subtype
      obtain ⟨k, _, ⟨e⟩⟩ := CommGroup.equiv_multiplicative_fin_int_of_isMulTorsionFree
        (A := ↥Z) (s := hS_fin.toFinset) (by rw [Set.Finite.coe_toFinset]; exact hS_gen)
      obtain ⟨w, hw1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp (Group.IsNilpotent.center_ne_bot H)
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
        subst hk0; exact not_subsingleton_iff_nontrivial.mpr ⟨⟨w, 1, hw1⟩⟩ e.toEquiv.subsingleton
      let i₀ : Fin k := ⟨0, hk_pos⟩
      let z₀ : Z := e.symm (Multiplicative.ofAdd (Pi.single i₀ (1 : ℤ))); let z : H := z₀.val
      have hz_ne : z ≠ 1 := fun h1 ↦ by
        have heq := congrArg e (Subtype.ext h1 : z₀ = 1); rw [e.apply_symm_apply, map_one] at heq
        simpa [Pi.single_eq_same] using congrFun (Multiplicative.ofAdd.injective heq) i₀
      let N := Subgroup.zpowers z; have hN_le_Z : N ≤ Z := Subgroup.zpowers_le_of_mem z₀.property
      have : N.Normal := Subgroup.normal_of_le_center hN_le_Z
      let Q := H ⧸ N; let p : H →* Q := QuotientGroup.mk' N
      have : Group.FG Q := Group.fg_of_surjective (QuotientGroup.mk'_surjective N)
      have hQ_tf : IsMulTorsionFree Q := by
        rw [Group.isMulTorsionFree_iff_pow_eq_one]; intro r hr q hqr
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
        have hxr_N : x ^ r ∈ N :=
          (QuotientGroup.eq_one_iff (x ^ r)).mp (by simpa [← map_pow] using hqr)
        have hx_Z : x ∈ Z := Subgroup.mem_center_iff.mpr fun y ↦ by
          have hxr_Z : x ^ r ∈ Z := hN_le_Z hxr_N
          have hucs : ∀ k : ℕ, ∀ w ∈ Subgroup.upperCentralSeries H k, Commute w x := fun k ↦ by
            induction k with
            | zero =>
              intro w hw
              exact (Subgroup.mem_bot.mp (Subgroup.upperCentralSeries_zero H ▸ hw)) ▸
                Commute.one_left x
            | succ k ih =>
              intro w hw
              have hcomm_xw : Commute x ⁅x, w⁆ := by
                simpa [commutatorElement_inv] using
                  (ih _ (Subgroup.mem_upperCentralSeries_succ_iff.mp hw x)).inv_left.symm
              have hpow_one : ⁅x, w⁆ ^ r = 1 := by
                rw [hcomm_xw.commutatorElement_pow_left]
                exact commutatorElement_eq_one_iff_commute.mpr
                  (Subgroup.mem_center_iff.mp hxr_Z w).symm
              exact (commutatorElement_eq_one_iff_commute.mp
                (Group.isMulTorsionFree_iff_pow_eq_one.mp ‹_› r hr ⁅x, w⁆ hpow_one)).symm
          exact (hucs (Group.nilpotencyClass H) y
            (Subgroup.upperCentralSeries_nilpotencyClass (G := H) ▸ Subgroup.mem_top y)).eq
        obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hxr_N
        have he_eq := congrArg e.toMonoidHom (Subtype.ext ht.symm : (⟨x, hx_Z⟩ : Z) ^ r = z₀ ^ t)
        rw [map_pow, map_zpow] at he_eq; change e ⟨x, hx_Z⟩ ^ r = e z₀ ^ t at he_eq
        rw [e.apply_symm_apply] at he_eq; let v : Fin k → ℤ := Multiplicative.toAdd (e ⟨x, hx_Z⟩)
        have hv_eq : (r : ℤ) • v = t • Pi.single i₀ (1 : ℤ) := by
          simpa [v, natCast_zsmul] using congrArg Multiplicative.toAdd he_eq
        have hv_single : v = v i₀ • Pi.single i₀ (1 : ℤ) := by
          ext j; by_cases hj : j = i₀
          · subst hj; simp
          · have hj_eq := congrFun hv_eq j
            simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hj, mul_zero] at hj_eq
            simp [hj, (mul_eq_zero.mp hj_eq).resolve_left (Int.natCast_ne_zero.mpr hr.ne')]
        have hx_z₀ : (⟨x, hx_Z⟩ : Z) = z₀ ^ (v i₀) := e.injective <| by
          rw [map_zpow, e.apply_symm_apply]; exact Multiplicative.toAdd.injective (by simpa [v])
        exact (QuotientGroup.eq_one_iff x).mpr ⟨v i₀, (congrArg Subtype.val hx_z₀).symm⟩
      have hN_inf : Infinite N := Infinite.of_injective
        (fun t : ℤ ↦ ⟨z ^ t, Subgroup.mem_zpowers_iff.mpr ⟨t, rfl⟩⟩) fun t₁ t₂ h ↦
        sub_eq_zero.mp ((IsMulTorsionFree.zpow_eq_one_iff_right hz_ne).mp
          (by rw [zpow_sub, show z ^ t₁ = z ^ t₂ from congrArg Subtype.val h, mul_inv_cancel]))
      have hN_len : 0 < Group.hirschLength N := Nat.pos_of_ne_zero fun h0 ↦
        not_finite_iff_infinite.mpr hN_inf (Group.hirschLength_eq_zero_iff_finite.mp h0)
      have hQ_lt : Group.hirschLength Q < n := by
        have hadd := Group.hirschLength_eq_add_quotient N
        change Group.hirschLength H = Group.hirschLength N + Group.hirschLength Q at hadd; omega
      obtain ⟨m', a', ha'⟩ := ih (Group.hirschLength Q) hQ_lt Q rfl
      choose b hb using fun j : Fin m' ↦ QuotientGroup.mk'_surjective N (a' j)
      let ι : Multiplicative ℤ →* H := zpowersHom H z
      have hι_inj : Function.Injective ι := fun t₁ t₂ ht ↦ Multiplicative.toAdd.injective
        (sub_eq_zero.mp ((IsMulTorsionFree.zpow_eq_one_iff_right hz_ne).mp
          (by rw [zpow_sub, ← zpowersHom_apply, ← zpowersHom_apply, ht, mul_inv_cancel])))
      have hι_range : ι.range = p.ker := by
        rw [QuotientGroup.ker_mk']; ext g; simp only [MonoidHom.mem_range, ι]
        exact ⟨fun ⟨t, ht⟩ ↦ ⟨Multiplicative.toAdd t, ht⟩,
          fun ⟨k, hk⟩ ↦ ⟨Multiplicative.ofAdd k, hk⟩⟩
      exact ⟨m' + 1, Fin.snoc b (ι (Multiplicative.ofAdd 1)),
        ha'.centralExtensionLift p ι hι_inj hι_range
          (hι_range ▸ (QuotientGroup.ker_mk' N).symm ▸ hN_le_Z) b hb⟩
    · have : Subsingleton H := not_nontrivial_iff_subsingleton.mp hnt
      refine ⟨0, Fin.elim0, ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _,
        fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩, fun i ↦ ?_, fun i ↦ Fin.elim0 i⟩⟩
      rw [Fin.eq_zero i, malcevSubgroup_zero_eq_top fun _ ↦ ⟨0, Subsingleton.elim _ _⟩]
      infer_instance

/-- Every finitely generated torsion-free nilpotent group `G` admits a Mal'cev basis of length
`Group.hirschLength G`. -/
theorem exists_isMalcevBasis_hirschLength_of_fg_isNilpotent_isMulTorsionFree (G : Type*) [Group G]
    [Group.FG G] [Group.IsNilpotent G] [IsMulTorsionFree G] :
    ∃ a : Fin (Group.hirschLength G) → G, IsMalcevBasis a := by
  obtain ⟨m, a, ha⟩ := exists_isMalcevBasis_of_fg_isNilpotent_isMulTorsionFree G
  have hm : Group.hirschLength G = m := ha.hirschLength_eq
  exact ⟨a ∘ Fin.cast hm, by subst hm; simpa using ha⟩

end Existence

/-! ### 4. Hall's Polynomial Multiplication and Powering Theorem -/

section HallPolynomial

private lemma descPochhammer_diff_rat (k : ℕ) :
    (descPochhammer ℚ (k + 1)).comp (Polynomial.X + 1) - descPochhammer ℚ (k + 1) =
      Polynomial.C ((k + 1 : ℕ) : ℚ) * descPochhammer ℚ k := by
  conv_lhs => arg 1; rw [descPochhammer_succ_left, Polynomial.mul_comp, Polynomial.X_comp,
    Polynomial.comp_assoc, show (Polynomial.X - 1 : Polynomial ℚ).comp (Polynomial.X + 1) =
      Polynomial.X by simp, Polynomial.comp_X]
  conv_lhs => arg 2; rw [descPochhammer_succ_right]
  rw [Polynomial.C_eq_natCast]; push_cast; ring

private lemma exists_poly_antideriv_rat (g : Polynomial ℚ) :
    ∃ p : Polynomial ℚ, p.eval 0 = 0 ∧ p.comp (Polynomial.X + 1) - p = g := by
  suffices h : ∀ n : ℕ, ∀ g : Polynomial ℚ, g.natDegree ≤ n →
      ∃ p : Polynomial ℚ, p.eval 0 = 0 ∧ p.comp (Polynomial.X + 1) - p = g from
    h g.natDegree g le_rfl
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro g _; by_cases hg0 : g = 0
    · exact ⟨0, by simp, by simp [hg0]⟩
    · let d := g.natDegree; let c := g.leadingCoeff
      let q := Polynomial.C (c / ((d + 1 : ℕ) : ℚ)) * descPochhammer ℚ (d + 1)
      have hq0 : q.eval 0 = 0 := by
        simp [q, descPochhammer_ne_zero_eval_zero ℚ (Nat.succ_ne_zero d)]
      have hq_diff : q.comp (Polynomial.X + 1) - q = Polynomial.C c * descPochhammer ℚ d := by
        rw [show q.comp (Polynomial.X + 1) - q = Polynomial.C (c / ((d + 1 : ℕ) : ℚ)) *
            ((descPochhammer ℚ (d + 1)).comp (Polynomial.X + 1) - descPochhammer ℚ (d + 1)) by
          simp only [q, Polynomial.mul_comp, Polynomial.C_comp]; ring,
          descPochhammer_diff_rat d, ← mul_assoc, ← Polynomial.C_mul,
          div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d))]
      let r := g - Polynomial.C c * descPochhammer ℚ d
      have hr_rec : ∃ p' : Polynomial ℚ, p'.eval 0 = 0 ∧ p'.comp (Polynomial.X + 1) - p' = r := by
        by_cases hr0 : r = 0
        · exact ⟨0, by simp, by simp [hr0]⟩
        · have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
          have hmon : (descPochhammer ℚ d).Monic := monic_descPochhammer ℚ d
          have hdeg_lt : r.degree < g.degree := Polynomial.degree_sub_lt_left (by
            rw [Polynomial.degree_eq_natDegree hg0, Polynomial.degree_eq_natDegree
              (mul_ne_zero (Polynomial.C_ne_zero.mpr hc_ne) hmon.ne_zero),
              Polynomial.natDegree_C_mul hc_ne, descPochhammer_natDegree]) hg0 (by
            rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hmon.leadingCoeff, mul_one])
          exact ih r.natDegree
            (by have := Polynomial.natDegree_lt_natDegree hr0 hdeg_lt; omega) r le_rfl
      obtain ⟨p', hp'0, hp'diff⟩ := hr_rec
      refine ⟨q + p', by simp [hq0, hp'0], ?_⟩; rw [Polynomial.add_comp]
      linear_combination hq_diff + hp'diff

private lemma exists_poly_antideriv {A : Type*} [CommRing A] [Algebra ℚ A] (g : Polynomial A) :
    ∃ p : Polynomial A, p.eval 0 = 0 ∧ p.comp (Polynomial.X + 1) - p = g := by
  classical
  choose q hq0 hqdiff using fun d : ℕ ↦ exists_poly_antideriv_rat (Polynomial.X ^ d)
  refine ⟨∑ d ∈ g.support, Polynomial.C (g.coeff d) * (q d).map (algebraMap ℚ A), ?_, ?_⟩
  · rw [← Polynomial.coe_evalRingHom, map_sum]; refine Finset.sum_eq_zero fun d _ ↦ ?_
    simp [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, hq0 d]
  · rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib]
    conv_lhs => arg 2; ext d; rw [Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub,
      ← Polynomial.map_X (algebraMap ℚ A), ← Polynomial.map_one (algebraMap ℚ A),
      ← Polynomial.map_add (algebraMap ℚ A), ← Polynomial.map_comp,
      ← Polynomial.map_sub, hqdiff d, Polynomial.map_pow, Polynomial.map_X]
    exact g.as_sum_support_C_mul_X_pow.symm

private noncomputable def toPoly (σ : Type*) :
    MvPolynomial (σ ⊕ Unit) ℚ →ₐ[ℚ] Polynomial (MvPolynomial σ ℚ) :=
  MvPolynomial.aeval (Sum.elim (fun s ↦ Polynomial.C (MvPolynomial.X s)) (fun _ ↦ Polynomial.X))

private noncomputable def ofPoly (σ : Type*) :
    Polynomial (MvPolynomial σ ℚ) →+* MvPolynomial (σ ⊕ Unit) ℚ :=
  Polynomial.eval₂RingHom (MvPolynomial.rename Sum.inl).toRingHom (MvPolynomial.X (Sum.inr ()))

private lemma eval_toPoly {σ : Type*} (v : σ → ℚ) (z : ℚ) (f : MvPolynomial (σ ⊕ Unit) ℚ) :
    ((toPoly σ f).map (MvPolynomial.eval v)).eval z =
      MvPolynomial.eval (Sum.elim v (fun _ ↦ z)) f := by
  let lhs : MvPolynomial (σ ⊕ Unit) ℚ →+* ℚ := (Polynomial.evalRingHom z).comp
    ((Polynomial.mapRingHom (MvPolynomial.eval v)).comp (toPoly σ).toRingHom)
  change lhs f = MvPolynomial.eval (Sum.elim v (fun _ ↦ z)) f; congr 1
  exact MvPolynomial.ringHom_ext (fun q ↦ by simp [lhs, toPoly])
    (by rintro (s | ⟨⟩) <;> simp [lhs, toPoly])

private lemma eval_ofPoly {σ : Type*} (v : σ → ℚ) (z : ℚ) (p : Polynomial (MvPolynomial σ ℚ)) :
    MvPolynomial.eval (Sum.elim v (fun _ ↦ z)) (ofPoly σ p) =
      (p.map (MvPolynomial.eval v)).eval z := by
  let lhs := (MvPolynomial.eval (Sum.elim v (fun _ ↦ z))).comp (ofPoly σ)
  let rhs := (Polynomial.evalRingHom z).comp (Polynomial.mapRingHom (MvPolynomial.eval v))
  change lhs p = rhs p; congr 1
  exact Polynomial.ringHom_ext' (MvPolynomial.ringHom_ext (fun _ ↦ by simp [lhs, rhs, ofPoly])
    (fun _ ↦ by simp [lhs, rhs, ofPoly])) (by simp [lhs, rhs, ofPoly])

private lemma exists_mvPolynomial_of_diff {σ : Type*} (f : (σ → ℤ) → ℤ → ℤ)
    (P₀ : MvPolynomial σ ℚ) (h₀ : ∀ v, (f v 0 : ℚ) = MvPolynomial.eval (fun s ↦ (v s : ℚ)) P₀)
    (D : MvPolynomial (σ ⊕ Unit) ℚ) (hD : ∀ v z, (f v (z + 1) - f v z : ℚ) =
      MvPolynomial.eval (Sum.elim (fun s ↦ (v s : ℚ)) (fun _ ↦ (z : ℚ))) D) :
    ∃ F : MvPolynomial (σ ⊕ Unit) ℚ, ∀ v z, (f v z : ℚ) =
      MvPolynomial.eval (Sum.elim (fun s ↦ (v s : ℚ)) (fun _ ↦ (z : ℚ))) F := by
  obtain ⟨p, hp0, hpdiff⟩ := exists_poly_antideriv (toPoly σ D)
  refine ⟨MvPolynomial.rename Sum.inl P₀ + ofPoly σ p, fun v z ↦ ?_⟩
  let vℚ : σ → ℚ := fun s ↦ (v s : ℚ)
  have heval_F : ∀ t : ℚ, MvPolynomial.eval (Sum.elim vℚ (fun _ ↦ t))
      (MvPolynomial.rename Sum.inl P₀ + ofPoly σ p) =
      MvPolynomial.eval vℚ P₀ + (p.map (MvPolynomial.eval vℚ)).eval t := fun t ↦ by
    rw [map_add, MvPolynomial.eval_rename, eval_ofPoly]; rfl
  have hstep : ∀ t : ℤ, MvPolynomial.eval (Sum.elim vℚ (fun _ ↦ ((t + 1 : ℤ) : ℚ)))
        (MvPolynomial.rename Sum.inl P₀ + ofPoly σ p) -
      MvPolynomial.eval (Sum.elim vℚ (fun _ ↦ (t : ℚ)))
        (MvPolynomial.rename Sum.inl P₀ + ofPoly σ p) = (f v (t + 1) - f v t : ℚ) := fun t ↦ by
    rw [heval_F, heval_F, hD v t, ← eval_toPoly vℚ (t : ℚ) D, ← hpdiff]
    simp only [Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_one, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Int.cast_add, Int.cast_one]; ring
  induction z using Int.induction_on with
  | zero => rw [heval_F, Int.cast_zero, Polynomial.eval_map, Polynomial.eval₂_at_zero,
      Polynomial.coeff_zero_eq_eval_zero, hp0, map_zero, add_zero, h₀ v]
  | succ z ih => have hs := hstep z; rw [ih] at hs; push_cast at hs ⊢; linarith
  | pred z ih =>
    have hs := hstep (-z - 1); rw [show (-z - 1 + 1 : ℤ) = -z by ring, ih] at hs
    push_cast at hs ⊢; linarith

private lemma coords_aut_eq_add_trunc {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}
    (ha : IsMalcevBasis a) (φ : G ≃* G)
    (hφ : ∀ j : Fin m, (a j)⁻¹ * φ (a j) ∈ malcevSubgroup a j.succ) (i : Fin m) (u : Fin m → ℤ) :
    (∀ j : Fin m, j.val < i.val →
      ha.coords (φ (malcevProd a u)) j = ha.coords (φ (malcevProd a (splitLo i.val u))) j) ∧
    ha.coords (φ (malcevProd a u)) i = u i + ha.coords (φ (malcevProd a (splitLo i.val u))) i := by
  have : (malcevSubgroup a i.succ).Normal := ha.normal_malcevSubgroup i.succ
  let qN := QuotientGroup.mk' (malcevSubgroup a i.succ)
  have hφ_sub : ∀ l : Fin (m + 1), ∀ x ∈ malcevSubgroup a l, φ x ∈ malcevSubgroup a l := by
    intro l x hx; rw [malcevSubgroup_def] at hx
    refine Subgroup.closure_induction (fun _ ⟨j, hj, h⟩ ↦ ?_) (by rw [map_one]; exact one_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb)
      (fun _ _ ha ↦ by rw [map_inv]; exact inv_mem ha) hx
    subst h; simpa using mul_mem (a_mem_malcevSubgroup a hj)
      (malcevSubgroup_antitone a (Nat.le_trans hj j.castSucc_le_succ) (hφ j))
  have hgw_K : (φ (malcevProd a (splitLo i.val u)))⁻¹ * φ (malcevProd a u) ∈
      malcevSubgroup a i.castSucc := by
    simpa [malcevProd_split i.val a u, map_mul] using
      hφ_sub i.castSucc _ (splitHi_mem_malcevSubgroup a i.castSucc u)
  have hgw_N : qN (φ (malcevProd a u)) =
      qN (φ (malcevProd a (splitLo i.val u))) * qN (a i ^ u i) := by
    have hdiff : (a i ^ u i)⁻¹ * malcevProd a (splitHi i.val u) ∈ malcevSubgroup a i.succ :=
      QuotientGroup.eq.mp (qN_splitHi ha i u).symm
    have hq_φhi : qN (φ (malcevProd a (splitHi i.val u))) = qN (φ (a i ^ u i)) := by
      have h1 := hφ_sub i.succ _ hdiff; rw [map_mul, map_inv] at h1
      exact (QuotientGroup.eq.mpr h1).symm
    have hq_ai : qN (φ (a i)) = qN (a i) := (QuotientGroup.eq.mpr (hφ i)).symm
    rw [malcevProd_split i.val a u, map_mul, map_mul, hq_φhi]; simp only [map_zpow, hq_ai]
  exact coords_eq_add_of_qK_qN ha i (u i) hgw_K hgw_N

private lemma tail_isMalcevBasis {G : Type*} [Group G] {m : ℕ} {a : Fin (m + 1) → G}
    (ha : IsMalcevBasis a) :
    let H := malcevSubgroup a (0 : Fin (m + 1)).succ
    let b : Fin m → ↥H := fun i ↦
      ⟨a i.succ, a_mem_malcevSubgroup a (Nat.succ_le_succ (Nat.zero_le i.val))⟩
    IsMalcevBasis b := by
  intro H b
  have hprod_coe : ∀ y : Fin m → ℤ, ((malcevProd b y : ↥H) : G) = malcevProd a (Fin.cons 0 y) := by
    intro y; change H.subtype (malcevProd b y) = malcevProd a (Fin.cons 0 y)
    rw [malcevProd_map, show H.subtype ∘ b = Fin.tail a from rfl]
    conv_rhs => rw [← Fin.cons_self_tail a]; rw [malcevProd_cons, zpow_zero, one_mul]
  have hbij : Function.Bijective (malcevProd b) := by
    refine ⟨fun y₁ y₂ h ↦ ?_, fun h ↦ ⟨fun j ↦ ha.coords h.val j.succ, Subtype.ext ?_⟩⟩
    · have hcons := ha.injective
        ((hprod_coe y₁).symm.trans ((congrArg Subtype.val h).trans (hprod_coe y₂)))
      ext j; simpa using congrFun hcons j.succ
    · rw [hprod_coe]; have h0 : ha.coords h.val 0 = 0 :=
        (ha.mem_malcevSubgroup_iff_forall_lt_coords_eq_zero _ _).mp h.property 0 Nat.zero_lt_one
      have hcons : Fin.cons 0 (fun j : Fin m ↦ ha.coords h.val j.succ) = ha.coords h.val := by
        ext j; induction j using Fin.cases <;> simp [h0]
      rw [hcons, ha.malcevProd_coords]
  have hsub_eq : ∀ i : Fin (m + 1),
      malcevSubgroup b i = (malcevSubgroup a i.succ).subgroupOf H := by
    intro i; apply Subgroup.map_injective H.subtype_injective
    rw [malcevSubgroup_map, Subgroup.map_subgroupOf_eq_of_le
      (malcevSubgroup_antitone a (Nat.succ_le_succ (Nat.zero_le i.val))),
      malcevSubgroup_def, malcevSubgroup_def]
    congr 1; ext g; simp only [Set.mem_ofPred_eq, Function.comp_def, Subgroup.coe_subtype]
    refine ⟨fun ⟨j, hij, h⟩ ↦ ⟨j.succ, Nat.succ_le_succ hij, h⟩, fun ⟨k, hik, h⟩ ↦ ?_⟩
    obtain ⟨j, hj⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Nat.lt_of_lt_of_le (Nat.succ_pos i.val) hik).ne'
    exact ⟨⟨j, by have := k.isLt; omega⟩, Nat.le_of_succ_le_succ (by simpa [hj] using hik),
      h.trans (congrArg a (Fin.ext (by simp [hj])))⟩
  refine ⟨hbij, fun i ↦ hsub_eq i ▸ (ha.normal_malcevSubgroup i.succ).subgroupOf H, fun i ↦ ?_⟩
  have hle : ∀ l : Fin (m + 1), malcevSubgroup a l.succ ≤ H := fun l ↦
    malcevSubgroup_antitone a (Nat.succ_le_succ (Nat.zero_le _))
  rw [hsub_eq i.castSucc, hsub_eq i.succ,
    ← Subgroup.map_le_map_iff_of_injective H.subtype_injective, Subgroup.map_commutator,
    Subgroup.map_subgroupOf_eq_of_le (hle _), Subgroup.map_subgroupOf_eq_of_le (hle _)]
  exact (Subgroup.commutator_mono (by simp) le_rfl).trans
    (ha.commutator_top_malcevSubgroup_le i.succ)

private lemma mvPoly_eval_aeval {σ τ : Type*} (s : σ → ℚ) (g : τ → MvPolynomial σ ℚ)
    (φ : MvPolynomial τ ℚ) : MvPolynomial.eval s (MvPolynomial.aeval g φ) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval s (g i)) φ := by
  rw [MvPolynomial.map_aeval, show (MvPolynomial.eval s).comp (algebraMap ℚ (MvPolynomial σ ℚ)) =
    RingHom.id ℚ from RingHom.ext fun x ↦ by simp]; rfl

private lemma mvPoly_comp_mul {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}
    (ha : IsMalcevBasis a) (P : Fin m → MvPolynomial (Fin m ⊕ Fin m) ℚ)
    (hP : ∀ (x y : Fin m → ℤ) (i : Fin m), (ha.coords (malcevProd a x * malcevProd a y) i : ℚ) =
      MvPolynomial.eval (Sum.elim (fun j ↦ (x j : ℚ)) (fun j ↦ (y j : ℚ))) (P i))
    {σ : Type*} (f₁ f₂ : (σ → ℤ) → (Fin m → ℤ)) (F₁ F₂ : Fin m → MvPolynomial σ ℚ)
    (hF₁ : ∀ v j, (f₁ v j : ℚ) = MvPolynomial.eval (fun s ↦ (v s : ℚ)) (F₁ j))
    (hF₂ : ∀ v j, (f₂ v j : ℚ) = MvPolynomial.eval (fun s ↦ (v s : ℚ)) (F₂ j)) :
    ∃ R : Fin m → MvPolynomial σ ℚ, ∀ v i,
      (ha.coords (malcevProd a (f₁ v) * malcevProd a (f₂ v)) i : ℚ) =
        MvPolynomial.eval (fun s ↦ (v s : ℚ)) (R i) :=
  ⟨fun i ↦ MvPolynomial.aeval (Sum.elim F₁ F₂) (P i), fun v i ↦ by
    rw [hP, mvPoly_eval_aeval]; congr 1; ext (j | j) <;> simp [hF₁, hF₂]⟩

private lemma mvPoly_comp_zpow {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}
    (ha : IsMalcevBasis a) (Q : Fin m → MvPolynomial (Fin m ⊕ Unit) ℚ)
    (hQ : ∀ (x : Fin m → ℤ) (z : ℤ) (i : Fin m), (ha.coords ((malcevProd a x) ^ z) i : ℚ) =
      MvPolynomial.eval (Sum.elim (fun j ↦ (x j : ℚ)) (fun _ ↦ (z : ℚ))) (Q i))
    {σ : Type*} (f : (σ → ℤ) → (Fin m → ℤ)) (g : (σ → ℤ) → ℤ)
    (F : Fin m → MvPolynomial σ ℚ) (G_poly : MvPolynomial σ ℚ)
    (hF : ∀ v j, (f v j : ℚ) = MvPolynomial.eval (fun s ↦ (v s : ℚ)) (F j))
    (hG : ∀ v, (g v : ℚ) = MvPolynomial.eval (fun s ↦ (v s : ℚ)) G_poly) :
    ∃ R : Fin m → MvPolynomial σ ℚ, ∀ v i,
      (ha.coords ((malcevProd a (f v)) ^ (g v)) i : ℚ) =
        MvPolynomial.eval (fun s ↦ (v s : ℚ)) (R i) :=
  ⟨fun i ↦ MvPolynomial.aeval (Sum.elim F (fun _ ↦ G_poly)) (Q i), fun v i ↦ by
    rw [hQ, mvPoly_eval_aeval]; congr 1; ext (j | ⟨⟩) <;> simp [hF, hG]⟩

private lemma hall_polynomial_aux (m : ℕ) :
    ∀ (G : Type*) [Group G] (a : Fin m → G) (ha : IsMalcevBasis a),
      (∃ P : Fin m → MvPolynomial (Fin m ⊕ Fin m) ℚ, ∀ (x y : Fin m → ℤ) (i : Fin m),
        (ha.coords (malcevProd a x * malcevProd a y) i : ℚ) =
          MvPolynomial.eval (Sum.elim (fun j ↦ (x j : ℚ)) (fun j ↦ (y j : ℚ))) (P i)) ∧
      (∃ Q : Fin m → MvPolynomial (Fin m ⊕ Unit) ℚ, ∀ (x : Fin m → ℤ) (z : ℤ) (i : Fin m),
        (ha.coords ((malcevProd a x) ^ z) i : ℚ) =
          MvPolynomial.eval (Sum.elim (fun j ↦ (x j : ℚ)) (fun _ ↦ (z : ℚ))) (Q i)) := by
  induction m with
  | zero => intro _ _ _ _; exact ⟨⟨Fin.elim0, fun _ _ i ↦ Fin.elim0 i⟩,
      ⟨Fin.elim0, fun _ _ i ↦ Fin.elim0 i⟩⟩
  | succ m ih =>
    intro G _ a ha; let H := malcevSubgroup a (0 : Fin (m + 1)).succ
    have : H.Normal := ha.normal_malcevSubgroup (0 : Fin (m + 1)).succ
    let b : Fin m → ↥H := fun i ↦
      ⟨a i.succ, a_mem_malcevSubgroup a (Nat.succ_le_succ (Nat.zero_le i.val))⟩
    have hb : IsMalcevBasis b := tail_isMalcevBasis ha
    have hprod_cons : ∀ (x₀ : ℤ) (x' : Fin m → ℤ),
        malcevProd a (Fin.cons x₀ x') = a 0 ^ x₀ * H.subtype (malcevProd b x') := fun _ _ ↦ by
      (conv_lhs => rw [← Fin.cons_self_tail a]); rw [malcevProd_cons, malcevProd_map]; rfl
    obtain ⟨⟨P_H, hP_H⟩, ⟨Q_H, hQ_H⟩⟩ := ih ↥H b hb
    let conjPow : ℤ → ↥H ≃* ↥H := fun k ↦
      { toFun := fun h ↦ ⟨(a 0 ^ k)⁻¹ * h.val * a 0 ^ k, by
          rw [show (a 0 ^ k)⁻¹ * h.val * a 0 ^ k = a 0 ^ (-k) * h.val * (a 0 ^ (-k))⁻¹ by simp]
          exact ‹H.Normal›.conj_mem h.val h.property _⟩
        invFun := fun h ↦ ⟨a 0 ^ k * h.val * (a 0 ^ k)⁻¹, ‹H.Normal›.conj_mem h.val h.property _⟩
        left_inv := fun _ ↦ Subtype.ext (by simp [mul_assoc])
        right_inv := fun _ ↦ Subtype.ext (by simp [mul_assoc])
        map_mul' := fun _ _ ↦ Subtype.ext (by simp [mul_assoc]) }
    have hconjPow_comm : ∀ (k : ℤ) (h : ↥H), (h : G) * a 0 ^ k = a 0 ^ k * (conjPow k h : G) :=
      fun _ _ ↦ by simp [conjPow, mul_assoc]
    have hconjPow_step : ∀ (k : ℤ) (h : ↥H), conjPow (k + 1) h = conjPow 1 (conjPow k h) :=
      fun _ _ ↦ Subtype.ext <| by simp [conjPow, zpow_add_one, mul_assoc]
    have hconjPow_zero : ∀ h : ↥H, conjPow 0 h = h := fun _ ↦ Subtype.ext (by simp [conjPow])
    have hconjPow_unip : ∀ (k : ℤ) (j : Fin m),
        (b j)⁻¹ * conjPow k (b j) ∈ malcevSubgroup b j.succ := fun k j ↦ by
      rw [← Subgroup.mem_map_iff_mem H.subtype_injective]
      have hsub_map : (malcevSubgroup b j.succ).map H.subtype = malcevSubgroup a j.succ.succ := by
        rw [malcevSubgroup_map, show H.subtype ∘ b = Fin.tail a from rfl, malcevSubgroup_def,
          malcevSubgroup_def]; congr 1; ext g; simp only [Set.mem_ofPred_eq]
        refine ⟨fun ⟨l, hl, h⟩ ↦ ⟨l.succ, Nat.succ_le_succ hl, h⟩, fun ⟨l, hl, h⟩ ↦ ?_⟩
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩
        · exact absurd hl (by simp)
        · exact ⟨l', Nat.le_of_succ_le_succ hl, h⟩
      rw [hsub_map, show H.subtype ((b j)⁻¹ * conjPow k (b j)) = ⁅(a j.succ)⁻¹, (a 0 ^ k)⁻¹⁆ by
        simp [conjPow, b, commutatorElement_def, mul_assoc], ← commutatorElement_inv]
      exact inv_mem (ha.commutator_top_malcevSubgroup_le j.succ (Subgroup.commutator_mem_commutator
        (Subgroup.mem_top _) (inv_mem (a_mem_malcevSubgroup a le_rfl))))
    have hconj1_pref : ∀ k : ℕ, k ≤ m → ∃ R : Fin m → MvPolynomial (Fin m) ℚ, ∀ u j,
        (hb.coords (conjPow 1 (malcevProd b (splitLo k u))) j : ℚ) =
          MvPolynomial.eval (fun s ↦ (u s : ℚ)) (R j) := by
      intro k; induction k with
      | zero => intro _; exact ⟨0, fun u j ↦ by
          simp [show splitLo 0 u = 0 from funext fun s ↦ by simp [splitLo]]⟩
      | succ k ihk =>
        intro hk; obtain ⟨R_k, hR_k⟩ := ihk (Nat.le_of_succ_le hk); let k₀ : Fin m := ⟨k, hk⟩
        have hsplit : ∀ u : Fin m → ℤ,
            malcevProd b (splitLo (k + 1) u) = malcevProd b (splitLo k u) * b k₀ ^ u k₀ := by
          intro u; have h1 := malcevProd_split k b (splitLo (k + 1) u)
          have hlo : splitLo k (splitLo (k + 1) u) = splitLo k u := by
            ext j; by_cases hj : j.val < k
            · simp [splitLo, hj, Nat.lt_succ_of_lt hj]
            · simp [splitLo, hj]
          have hhi : splitHi k (splitLo (k + 1) u) = fun j ↦ if k₀ = j then u k₀ else 0 := by
            ext j; by_cases hjk : k₀ = j
            · subst hjk; simp [splitHi, splitLo, k₀]
            · by_cases hj1 : j.val < k + 1
              · have hj2 : ¬ k ≤ j.val := fun hj2 ↦ hjk (Fin.ext (by simp [k₀]; omega))
                simp [splitHi, hjk, hj2]
              · simp [splitHi, splitLo, hjk, hj1]
          rwa [hlo, hhi, malcevProd_single] at h1
        obtain ⟨R_pow, hR_pow⟩ := mvPoly_comp_zpow hb Q_H hQ_H
          (fun _ ↦ hb.coords (conjPow 1 (b k₀))) (fun u ↦ u k₀)
          (fun j ↦ MvPolynomial.C (hb.coords (conjPow 1 (b k₀)) j : ℚ))
          (MvPolynomial.X k₀) (fun _ _ ↦ by simp) (fun _ ↦ by simp)
        obtain ⟨R_mul, hR_mul⟩ := mvPoly_comp_mul hb P_H hP_H
          (fun u ↦ hb.coords (conjPow 1 (malcevProd b (splitLo k u))))
          (fun u ↦ hb.coords (conjPow 1 (b k₀) ^ u k₀)) R_k R_pow hR_k
          (fun v i ↦ by simpa [hb.malcevProd_coords] using hR_pow v i)
        refine ⟨R_mul, fun u j ↦ ?_⟩
        rw [hsplit u, map_mul, map_zpow, ← hR_mul u j, hb.malcevProd_coords, hb.malcevProd_coords]
    choose R_pref hR_pref using fun i : Fin m ↦ hconj1_pref i.val i.isLt.le
    have hconjPow_poly : ∀ k : ℕ, k ≤ m → ∃ F : Fin m → MvPolynomial (Fin m ⊕ Unit) ℚ,
        ∀ (u : Fin m → ℤ) (z : ℤ) (i : Fin m), i.val < k →
          (hb.coords (conjPow z (malcevProd b u)) i : ℚ) =
            MvPolynomial.eval (Sum.elim (fun j ↦ (u j : ℚ)) (fun _ ↦ (z : ℚ))) (F i) := by
      intro k; induction k with
      | zero => intro _; exact ⟨0, fun _ _ i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
      | succ k ihk =>
        intro hk; obtain ⟨F_prev, hF_prev⟩ := ihk (Nat.le_of_succ_le hk); let k₀ : Fin m := ⟨k, hk⟩
        let D : MvPolynomial (Fin m ⊕ Unit) ℚ :=
          MvPolynomial.aeval (fun j ↦ if h : j.val < k then F_prev j else 0) (R_pref k₀ k₀)
        have hD : ∀ (u : Fin m → ℤ) (z : ℤ), (hb.coords (conjPow (z + 1) (malcevProd b u)) k₀ -
            hb.coords (conjPow z (malcevProd b u)) k₀ : ℚ) =
            MvPolynomial.eval (Sum.elim (fun j ↦ (u j : ℚ)) (fun _ ↦ (z : ℚ))) D := by
          intro u z; let v := hb.coords (conjPow z (malcevProd b u))
          rw [hconjPow_step z (malcevProd b u), ← hb.malcevProd_coords (conjPow z (malcevProd b u)),
            (coords_aut_eq_add_trunc hb (conjPow 1) (hconjPow_unip 1) k₀ _).2,
            hb.malcevProd_coords, ← Int.cast_sub, add_sub_cancel_left]
          change (hb.coords (conjPow 1 (malcevProd b (splitLo k₀.val v))) k₀ : ℚ) = _
          rw [show splitLo k₀.val v = splitLo k₀.val (splitLo k₀.val v) by
            ext j; by_cases hj : j.val < k₀.val <;> simp [splitLo, hj],
            hR_pref k₀ (splitLo k₀.val v) k₀, mvPoly_eval_aeval]
          refine congrArg (fun f ↦ MvPolynomial.eval f (R_pref k₀ k₀)) (funext fun j ↦ ?_)
          by_cases hj : j.val < k <;> simp [splitLo, k₀, hj, v, hF_prev u z j]
        obtain ⟨F_k, hF_k⟩ := exists_mvPolynomial_of_diff
          (fun u z ↦ hb.coords (conjPow z (malcevProd b u)) k₀)
          (MvPolynomial.X k₀) (fun u ↦ by simp [hconjPow_zero]) D hD
        refine ⟨fun i ↦ if i = k₀ then F_k else F_prev i, fun u z i hi ↦ ?_⟩
        by_cases hik : i = k₀
        · subst hik; simp [hF_k]
        · have hilt : i.val < k := by have := Fin.ext_iff.not.mp hik; simp [k₀] at this; omega
          simp [hik, hF_prev u z i hilt]
    obtain ⟨F_conj, hF_conj⟩ := hconjPow_poly m le_rfl
    constructor
    · obtain ⟨P_tail, hP_tail⟩ := mvPoly_comp_mul hb P_H hP_H (σ := Fin (m + 1) ⊕ Fin (m + 1))
        (fun xy ↦ hb.coords (conjPow (xy (Sum.inr 0))
          (malcevProd b (fun j : Fin m ↦ xy (Sum.inl j.succ)))))
        (fun xy j ↦ xy (Sum.inr j.succ))
        (fun j ↦ MvPolynomial.aeval (Sum.elim (fun s ↦ MvPolynomial.X (Sum.inl s.succ))
          (fun _ ↦ MvPolynomial.X (Sum.inr 0))) (F_conj j))
        (fun j ↦ MvPolynomial.X (Sum.inr j.succ)) (fun v j ↦ by
          rw [hF_conj (fun s ↦ v (Sum.inl s.succ)) (v (Sum.inr 0)) j j.isLt, mvPoly_eval_aeval]
          congr 1; ext (s | ⟨⟩) <;> simp) (fun _ _ ↦ by simp)
      refine ⟨Fin.cons (MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inr 0)) P_tail,
        fun x y i ↦ ?_⟩
      have hmul_eq : malcevProd a x * malcevProd a y = a 0 ^ (x 0 + y 0) *
          H.subtype (conjPow (y 0) (malcevProd b (Fin.tail x)) * malcevProd b (Fin.tail y)) := by
        rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, hprod_cons, hprod_cons]
        simp only [Subgroup.coe_subtype, mul_assoc]
        conv_lhs => rhs; rw [← mul_assoc, hconjPow_comm]
        rw [← mul_assoc (a 0 ^ x 0), ← mul_assoc (a 0 ^ x 0), ← zpow_add, mul_assoc]; rfl
      have hcoords_mul : ha.coords (malcevProd a x * malcevProd a y) = Fin.cons (x 0 + y 0)
          (hb.coords (conjPow (y 0) (malcevProd b (Fin.tail x)) * malcevProd b (Fin.tail y))) := by
        apply ha.injective; rw [ha.malcevProd_coords, hmul_eq, hprod_cons, hb.malcevProd_coords]
      rw [hcoords_mul]; induction i using Fin.cases with | zero => simp | succ i =>
        have hp := hP_tail (Sum.elim x y) i; simp only [Sum.elim_inl, Sum.elim_inr] at hp
        rw [hb.malcevProd_coords] at hp
        rw [show (fun s ↦ ((Sum.elim x y s : ℤ) : ℚ)) =
          Sum.elim (fun j ↦ (x j : ℚ)) (fun j ↦ (y j : ℚ)) from by ext (s | s) <;> rfl] at hp
        exact hp
    · let w : (Fin (m + 1) → ℤ) → ℤ → ↥H := fun x z ↦
        ⟨(a 0 ^ (z * x 0))⁻¹ * (malcevProd a x) ^ z, by
          change _ ∈ malcevSubgroup a ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩
          rw [← ha.ker_canonicalHom_eq_malcevSubgroup_one (Nat.succ_pos m), MonoidHom.mem_ker,
            map_mul, map_inv, map_zpow, map_zpow, IsMalcevBasis.canonicalHom_apply,
            IsMalcevBasis.canonicalHom_apply, ha.coords_malcevProd,
            show ha.coords (a 0) ⟨0, Nat.succ_pos m⟩ = 1 by
              simpa using ha.coords_zpow_apply 0 ⟨0, Nat.succ_pos m⟩ 1]
          simp [show (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 from rfl, ← ofAdd_zsmul]⟩
      have hw0 : ∀ x, w x 0 = 1 := fun x ↦ Subtype.ext (by simp [w])
      have hw_step : ∀ x z, w x (z + 1) = conjPow (x 0) (w x z) * malcevProd b (Fin.tail x) := by
        intro x z; apply Subtype.ext
        have hfac : malcevProd a x = a 0 ^ x 0 * H.subtype (malcevProd b (Fin.tail x)) := by
          conv_lhs => rw [← Fin.cons_self_tail x]; exact hprod_cons (x 0) (Fin.tail x)
        rw [show (w x (z + 1) : G) = (a 0 ^ (z * x 0 + x 0))⁻¹ *
          ((a 0 ^ (z * x 0) * (w x z : G)) * malcevProd a x) by simp [w, zpow_add_one, add_mul],
          hfac, zpow_add, mul_inv_rev]; simp only [mul_assoc, inv_mul_cancel_left]
        rw [← mul_assoc (w x z : G), hconjPow_comm, mul_assoc (a 0 ^ x 0), inv_mul_cancel_left]; rfl
      let vx : (Fin (m + 1) → ℤ) → ℤ → Fin (m + 1) ⊕ Unit → ℚ :=
        fun x z ↦ Sum.elim (fun s ↦ (x s : ℚ)) (fun _ ↦ (z : ℚ))
      have hpow_w : ∀ k : ℕ, k ≤ m → ∃ W : Fin m → MvPolynomial (Fin (m + 1) ⊕ Unit) ℚ,
          ∀ (x : Fin (m + 1) → ℤ) (z : ℤ) (i : Fin m), i.val < k →
            (hb.coords (w x z) i : ℚ) = MvPolynomial.eval (vx x z) (W i) := by
        intro k; induction k with
        | zero => intro _; exact ⟨0, fun _ _ i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
        | succ k ihk =>
          intro hk; obtain ⟨W_prev, hW_prev⟩ := ihk (Nat.le_of_succ_le hk)
          let k₀ : Fin m := ⟨k, hk⟩
          let W_lo : Fin m → MvPolynomial (Fin (m + 1) ⊕ Unit) ℚ :=
            fun j ↦ if j.val < k then W_prev j else 0
          let G_conj_lo : Fin m → MvPolynomial (Fin (m + 1) ⊕ Unit) ℚ := fun j ↦
            MvPolynomial.aeval (Sum.elim W_lo (fun _ ↦ MvPolynomial.X (Sum.inl 0))) (F_conj j)
          let G_conj_lo_t := fun j : Fin m ↦ if j.val < k then G_conj_lo j else 0
          let X'_lo : Fin m → MvPolynomial (Fin (m + 1) ⊕ Unit) ℚ :=
            fun j ↦ if j.val < k then MvPolynomial.X (Sum.inl j.succ) else 0
          let D := G_conj_lo k₀ + MvPolynomial.X (Sum.inl k₀.succ) +
            MvPolynomial.aeval (Sum.elim G_conj_lo_t X'_lo) (P_H k₀)
          have hD : ∀ (x : Fin (m + 1) → ℤ) (z : ℤ),
              (hb.coords (w x (z + 1)) k₀ - hb.coords (w x z) k₀ : ℚ) =
                MvPolynomial.eval (vx x z) D := by
            intro x z; let u := hb.coords (w x z); let g₁ := conjPow (x 0) (w x z)
            have hw_eq : w x (z + 1) = malcevProd b (hb.coords g₁) * malcevProd b (Fin.tail x) :=
              by rw [hw_step, hb.malcevProd_coords]
            have hmul := coords_mul_eq_add_trunc hb k₀ (hb.coords g₁) (Fin.tail x)
            have hg₁_aut := coords_aut_eq_add_trunc hb (conjPow (x 0)) (hconjPow_unip (x 0)) k₀ u
            rw [show conjPow (x 0) (malcevProd b u) = g₁ by
              simp [g₁, u, hb.malcevProd_coords]] at hg₁_aut
            have heval_conj : ∀ i : Fin m,
                (hb.coords (conjPow (x 0) (malcevProd b (splitLo k u))) i : ℚ) =
                  MvPolynomial.eval (vx x z) (G_conj_lo i) := fun i ↦ by
              rw [hF_conj (splitLo k u) (x 0) i i.isLt, mvPoly_eval_aeval]
              refine congrArg (fun f ↦ MvPolynomial.eval f (F_conj i)) (funext fun x' ↦ ?_)
              rcases x' with s | ⟨⟩
              · by_cases hs : s.val < k <;> simp [W_lo, splitLo, hs, u, hW_prev x z s]
              · simp [vx]
            have hlo_g₁ : ∀ j : Fin m, j.val < k → (hb.coords g₁ j : ℚ) =
                MvPolynomial.eval (vx x z) (G_conj_lo j) :=
              fun j hj ↦ (hg₁_aut.1 j hj).symm ▸ heval_conj j
            have htrunc_prod : (hb.coords (malcevProd b (splitLo k₀.val (hb.coords g₁)) *
                  malcevProd b (splitLo k₀.val (Fin.tail x))) k₀ : ℚ) = MvPolynomial.eval (vx x z)
                  (MvPolynomial.aeval (Sum.elim G_conj_lo_t X'_lo) (P_H k₀)) := by
              rw [hP_H, mvPoly_eval_aeval]
              refine congrArg (fun f ↦ MvPolynomial.eval f (P_H k₀)) (funext fun x' ↦ ?_)
              rcases x' with j | j <;> by_cases hj : j.val < k <;>
                simp [splitLo, k₀, G_conj_lo_t, X'_lo, hj, hlo_g₁ j, Fin.tail, vx]
            have hdiff_q : (hb.coords (malcevProd b (hb.coords g₁) * malcevProd b (Fin.tail x)) k₀ -
                hb.coords (w x z) k₀ : ℚ) =
                (hb.coords (conjPow (x 0) (malcevProd b (splitLo k u))) k₀ : ℚ) +
                  (x k₀.succ : ℚ) + (hb.coords (malcevProd b (splitLo k₀.val (hb.coords g₁)) *
                    malcevProd b (splitLo k₀.val (Fin.tail x))) k₀ : ℚ) := by
              rw [hmul, hg₁_aut.2, show Fin.tail x k₀ = x k₀.succ from rfl]
              push_cast; dsimp [u]; ring
            rw [hw_eq, hdiff_q, heval_conj k₀, htrunc_prod]; simp [D, vx]
          obtain ⟨W_k, hW_k⟩ := exists_mvPolynomial_of_diff
            (fun x z ↦ hb.coords (w x z) k₀) 0 (fun x ↦ by simp [hw0]) D hD
          refine ⟨fun i ↦ if i = k₀ then W_k else W_prev i, fun x z i hi ↦ ?_⟩
          by_cases hik : i = k₀
          · subst hik; simp [hW_k, vx]
          · have hilt : i.val < k := by have := Fin.ext_iff.not.mp hik; simp [k₀] at this; omega
            simp [hik, hW_prev x z i hilt]
      obtain ⟨W, hW⟩ := hpow_w m le_rfl
      refine ⟨Fin.cons (MvPolynomial.X (Sum.inr ()) * MvPolynomial.X (Sum.inl 0)) W, fun x z i ↦ ?_⟩
      have hcoords_pow :
          ha.coords ((malcevProd a x) ^ z) = Fin.cons (z * x 0) (hb.coords (w x z)) := by
        apply ha.injective; rw [ha.malcevProd_coords, show (malcevProd a x) ^ z =
          a 0 ^ (z * x 0) * (w x z : G) by simp [w], hprod_cons, hb.malcevProd_coords]; rfl
      rw [hcoords_pow]; induction i using Fin.cases with
      | zero => simp | succ i => simpa using hW x z i i.isLt

end HallPolynomial

namespace IsMalcevBasis

/-- **Hall's polynomial multiplication theorem**: in a group with a Mal'cev basis `a : Fin m → G`,
multiplication in Mal'cev coordinates is given by rational multivariate polynomials. -/
theorem exists_mvPolynomial_mul {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}
    (ha : IsMalcevBasis a) :
    ∃ P : Fin m → MvPolynomial (Fin m ⊕ Fin m) ℚ, ∀ (x y : Fin m → ℤ) (i : Fin m),
      (ha.coords (malcevProd a x * malcevProd a y) i : ℚ) =
        MvPolynomial.eval (Sum.elim (fun j ↦ (x j : ℚ)) (fun j ↦ (y j : ℚ))) (P i) :=
  (hall_polynomial_aux m G a ha).1

/-- **Hall's polynomial powering theorem**: in a group with a Mal'cev basis `a : Fin m → G`,
integer powering `(malcevProd a x) ^ z` in Mal'cev coordinates is given by rational multivariate
polynomials in `(x, z)`. -/
theorem exists_mvPolynomial_zpow {G : Type*} [Group G] {m : ℕ} {a : Fin m → G}
    (ha : IsMalcevBasis a) :
    ∃ Q : Fin m → MvPolynomial (Fin m ⊕ Unit) ℚ, ∀ (x : Fin m → ℤ) (z : ℤ) (i : Fin m),
      (ha.coords ((malcevProd a x) ^ z) i : ℚ) =
        MvPolynomial.eval (Sum.elim (fun j ↦ (x j : ℚ)) (fun _ ↦ (z : ℚ))) (Q i) :=
  (hall_polynomial_aux m G a ha).2

end IsMalcevBasis

/-! ### 5. Concrete `[Nontrivial]` Mal'cev Basis Witnesses -/

section Witnesses

/-- The standard coordinate generators form a Mal'cev basis of the `[Nontrivial]` free abelian
group `Fin 2 → Multiplicative ℤ`. -/
theorem isMalcevBasis_fin_two_multiplicative_int :
    IsMalcevBasis (fun i : Fin 2 ↦ Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ))) := by
  let a : Fin 2 → Fin 2 → Multiplicative ℤ := fun i ↦ Pi.mulSingle i (Multiplicative.ofAdd (1 : ℤ))
  have hprod : ∀ x : Fin 2 → ℤ, malcevProd a x = fun i ↦ Multiplicative.ofAdd (x i) := fun x ↦ by
    ext j; fin_cases j <;> simp [a, malcevProd_def, List.ofFn_succ]
  refine ⟨⟨fun x y h ↦ ?_, fun g ↦ ⟨fun i ↦ Multiplicative.toAdd (g i), ?_⟩⟩,
    fun _ ↦ inferInstance, fun _ ↦ ?_⟩
  · have h' : malcevProd a x = malcevProd a y := h; rw [hprod, hprod] at h'
    ext j; exact Multiplicative.ofAdd.injective (congrFun h' j)
  · change malcevProd a (fun i ↦ Multiplicative.toAdd (g i)) = g; rw [hprod]; ext j; simp
  · rw [Subgroup.commutator_le]
    exact fun x _ y _ ↦ (commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm x y)).symm ▸ one_mem _

/-- The discrete Heisenberg group `TauCeti.HeisenbergGroup ℤ` is `[Nontrivial]` and admits the
standard 3-element Mal'cev basis `(1, 0, 0), (0, 1, 0), (0, 0, 1)`. -/
theorem _root_.TauCeti.HeisenbergGroup.isMalcevBasis_int :
    IsMalcevBasis (![⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩] : Fin 3 → TauCeti.HeisenbergGroup ℤ) := by
  let a : Fin 3 → TauCeti.HeisenbergGroup ℤ := ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]
  have hpow : ∀ (x y z : ℤ), x * y = 0 → ∀ k : ℤ,
      (⟨x, y, z⟩ : TauCeti.HeisenbergGroup ℤ) ^ k = ⟨k * x, k * y, k * z⟩ := fun x y z hxy k ↦ by
    induction k using Int.induction_on with
    | zero => ext <;> simp
    | succ k ih =>
      rw [zpow_add_one, ih]; ext <;> [simp [add_mul]; simp [add_mul];
        (simp only [TauCeti.HeisenbergGroup.mul_z, mul_assoc, hxy, mul_zero]; ring)]
    | pred k ih =>
      rw [zpow_sub_one, ih]; ext <;> [(simp [sub_mul]; ring); (simp [sub_mul]; ring);
        (simp only [TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.inv_z,
          TauCeti.HeisenbergGroup.inv_y, mul_neg, neg_mul, neg_neg, mul_assoc, hxy, mul_zero]
         ring)]
  have hpow0 : ∀ k : ℤ, a 0 ^ k = ⟨k, 0, 0⟩ := fun k ↦ by simpa [a] using hpow 1 0 0 rfl k
  have hpow1 : ∀ k : ℤ, a 1 ^ k = ⟨0, k, 0⟩ := fun k ↦ by simpa [a] using hpow 0 1 0 rfl k
  have hpow2 : ∀ k : ℤ, a 2 ^ k = ⟨0, 0, k⟩ := fun k ↦ by simpa [a] using hpow 0 0 1 rfl k
  have hprod : ∀ x : Fin 3 → ℤ, malcevProd a x = ⟨x 0, x 1, x 2 + x 0 * x 1⟩ := fun x ↦ by
    rw [malcevProd_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [List.prod_cons, List.prod_nil, mul_one, Fin.isValue]
    change a 0 ^ x 0 * (a 1 ^ x 1 * a 2 ^ x 2) = _; rw [hpow0, hpow1, hpow2]; ext <;> simp
  have hbij : Function.Bijective (malcevProd a) := by
    refine ⟨fun x y h ↦ ?_, fun g ↦ ⟨![g.x, g.y, g.z - g.x * g.y], ?_⟩⟩
    · change malcevProd a x = malcevProd a y at h; rw [hprod, hprod] at h
      have hx0 : x 0 = y 0 := congrArg TauCeti.HeisenbergGroup.x h
      have hx1 : x 1 = y 1 := congrArg TauCeti.HeisenbergGroup.y h
      have hx2 : x 2 + x 0 * x 1 = y 2 + y 0 * y 1 := congrArg TauCeti.HeisenbergGroup.z h
      ext i; fin_cases i <;> [exact hx0; exact hx1; (rw [hx0, hx1] at hx2; dsimp; linarith)]
    · rw [hprod]; ext <;> simp
  let px : TauCeti.HeisenbergGroup ℤ →* Multiplicative ℤ :=
    { toFun := fun g ↦ Multiplicative.ofAdd g.x, map_one' := rfl, map_mul' := fun _ _ ↦ by simp }
  have hsub1 : malcevSubgroup a 1 = px.ker := by
    refine le_antisymm ?_ fun g hg ↦ ?_
    · rw [malcevSubgroup_def, Subgroup.closure_le]
      rintro _ ⟨j, hj, rfl⟩; fin_cases j <;> simp_all [px, a]
    · rw [show g = a 1 ^ g.y * a 2 ^ g.z by
        rw [hpow1, hpow2]; ext <;> simp [Multiplicative.ofAdd.injective hg]]
      exact mul_mem (zpow_mem (a_mem_malcevSubgroup a (j := 1) (by decide)) _)
        (zpow_mem (a_mem_malcevSubgroup a (j := 2) (by decide)) _)
  have hsub2 : malcevSubgroup a 2 = TauCeti.HeisenbergGroup.zAxis := by
    refine le_antisymm ?_ fun g hg ↦ ?_
    · rw [malcevSubgroup_def, Subgroup.closure_le]
      rintro _ ⟨j, hj, rfl⟩; fin_cases j <;> simp_all [a]
    · obtain ⟨hx, hy⟩ := TauCeti.HeisenbergGroup.mem_zAxis_iff.mp hg
      rw [show g = a 2 ^ g.z by rw [hpow2]; ext <;> simp [hx, hy]]
      exact zpow_mem (a_mem_malcevSubgroup a (j := 2) (by decide)) _
  refine ⟨hbij, fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · change (malcevSubgroup a 0).Normal; rw [malcevSubgroup_zero_eq_top hbij.2]; infer_instance
    · change (malcevSubgroup a 1).Normal; rw [hsub1]; infer_instance
    · change (malcevSubgroup a 2).Normal; rw [hsub2]
      exact Subgroup.normal_of_le_center TauCeti.HeisenbergGroup.zAxis_le_center
    · change (malcevSubgroup a (Fin.last 3)).Normal; rw [malcevSubgroup_last_eq_bot]; infer_instance
  · fin_cases i
    · change ⁅⊤, malcevSubgroup a 0⁆ ≤ malcevSubgroup a 1; rw [hsub1, Subgroup.commutator_le]
      intro x _ y _; change px ⁅x, y⁆ = 1; simp [px, TauCeti.HeisenbergGroup.commutatorElement_eq]
    · change ⁅⊤, malcevSubgroup a 1⁆ ≤ malcevSubgroup a 2; rw [hsub2, Subgroup.commutator_le]
      exact fun x _ y _ ↦ TauCeti.HeisenbergGroup.commutatorElement_mem_zAxis x y
    · change ⁅⊤, malcevSubgroup a 2⁆ ≤ malcevSubgroup a (Fin.last 3)
      rw [malcevSubgroup_last_eq_bot, hsub2, le_bot_iff,
        Subgroup.commutator_eq_bot_iff_le_centralizer]
      exact fun x _ y hy ↦
        (Subgroup.mem_center_iff.mp (TauCeti.HeisenbergGroup.zAxis_le_center hy) x).symm

/-- Negative `[Nontrivial]` witness: the infinite dihedral group `DihedralGroup 0` is infinite and
solvable (virtually abelian), yet admits no Mal'cev basis because it contains elements of order
`2`. -/
theorem not_isMalcevBasis_dihedralGroup_zero :
    ¬ ∃ (m : ℕ) (a : Fin m → DihedralGroup 0), IsMalcevBasis a := by
  rintro ⟨m, a, ha⟩; have hsq : (DihedralGroup.sr (0 : ZMod 0)) ^ 2 = 1 := by
    rw [sq, DihedralGroup.sr_mul_sr, sub_self]; rfl
  cases (Group.isMulTorsionFree_iff_pow_eq_one.mp ha.isMulTorsionFree) 2 Nat.two_pos _ hsq

end Witnesses

end Group
