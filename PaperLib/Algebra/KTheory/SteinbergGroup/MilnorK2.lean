module

public import PaperLib.Algebra.KTheory.SteinbergGroup.Basic

import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.GroupTheory.Commutator.Map
import TauCeti.GroupTheory.Commutator.Product
import TauCeti.GroupTheory.Commutator.Subgroup

/-!
# Unipotent Root Subgroups, Milnor's Centrality Theorem, and Product Additivity for `K₂`

Building on `PaperLib.Algebra.KTheory.SteinbergGroup.Basic`, this module develops the internal
unipotent root-subgroup structure of the stable Steinberg group
`PaperLib.Algebra.KTheory.SteinbergGroup R`, proves
Milnor's centrality theorem identifying Milnor's `K₂` group with the center of `St(R)`, and
establishes finite product additivity for both `St` and `K₂`:

* Lower-index subgroups `S_n` (`PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup n R`)
  and the unipotent
  column and row subgroups `P_n` (`PaperLib.Algebra.KTheory.SteinbergGroup.upperColSubgroup n R`)
  and `Q_n`
  (`PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup n R`), showing that `P_n` and `Q_n`
  are abelian,
  normalized by `S_n`, and map injectively into `GL(R)` under `SteinbergGroup.toStableGL R`;
* Milnor's centrality theorem `PaperLib.Algebra.KTheory.SteinbergGroup.ker_toStableGL_eq_center`:
  `ker(toStableGL R) = Subgroup.center (SteinbergGroup R)`;
* Milnor's group `K₂(R)` (`PaperLib.Algebra.KTheory.AlgebraicK2 R`) as a commutative group, its
  central extension
  inclusion `PaperLib.Algebra.KTheory.AlgebraicK2.subtype`, and covariant functoriality
  `PaperLib.Algebra.KTheory.AlgebraicK2.map`;
* Canonical product decompositions `PaperLib.Algebra.KTheory.SteinbergGroup.prodEquiv : St(R₁ × R₂)
  ≃* St(R₁) ×
  St(R₂)` and `PaperLib.Algebra.KTheory.AlgebraicK2.prodEquiv : K₂(R₁ × R₂) ≃* K₂(R₁) × K₂(R₂)`.

## Main declarations

* `PaperLib.Algebra.KTheory.SteinbergGroup.lowerIndexSubgroup`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.upperColSubgroup`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.upperColHom`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowSubgroup`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.lowerRowHom`: lower-index and unipotent column/row
  subgroups, with
  injectivity under `toStableGL` and normalization by `lowerIndexSubgroup`.
* `PaperLib.Algebra.KTheory.SteinbergGroup.ker_toStableGL_eq_center`: Milnor's centrality theorem
  `ker(toStableGL R) = Subgroup.center (SteinbergGroup R)`.
* `PaperLib.Algebra.KTheory.AlgebraicK2`, `PaperLib.Algebra.KTheory.AlgebraicK2.instCommGroup`,
  `PaperLib.Algebra.KTheory.AlgebraicK2.instSubsingleton`,
  `PaperLib.Algebra.KTheory.AlgebraicK2.subtype`,
  `PaperLib.Algebra.KTheory.AlgebraicK2.map`: Milnor's `K₂(R)` as a commutative group, central
  extension inclusion,
  and covariant functor.
* `PaperLib.Algebra.KTheory.SteinbergGroup.inl`, `PaperLib.Algebra.KTheory.SteinbergGroup.inr`,
  `PaperLib.Algebra.KTheory.SteinbergGroup.prodEquiv`,
  `PaperLib.Algebra.KTheory.AlgebraicK2.prodEquiv`: coordinate inclusions and
  canonical product decompositions `St(R₁ × R₂) ≃* St(R₁) × St(R₂)` and
  `K₂(R₁ × R₂) ≃* K₂(R₁) × K₂(R₂)`.

## References

* Huynh Viet Khanh, Vo Hoang Thanh, *Matrix generators for the unit groups of $L_K(1,d)$*,
  arXiv:2607.10351 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Matrix
open scoped commutatorElement
open TauCeti

namespace PaperLib.Algebra.KTheory

/-! ## Lower-index and unipotent column/row subgroups of `St(R)` -/
namespace SteinbergGroup
section UnipotentSubgroups

private lemma commute_list_ofFn_prod {n : ℕ} {G : Type*} [Group G] (a : G) (f : Fin n → G)
    (hcomm : ∀ i : Fin n, Commute a (f i)) : Commute a (List.ofFn f).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]; exact (hcomm 0).mul_right (ih _ fun i ↦ hcomm i.succ)

private lemma list_ofFn_prod_mul {n : ℕ} {G : Type*} [Group G] (f g : Fin n → G)
    (hcomm : ∀ i j : Fin n, Commute (f i) (g j)) :
    (List.ofFn fun i ↦ f i * g i).prod = (List.ofFn f).prod * (List.ofFn g).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, ih _ _ fun i j ↦ hcomm i.succ j.succ]
    have hga := (commute_list_ofFn_prod (g 0) _ fun i : Fin n ↦ (hcomm i.succ 0).symm).eq
    rw [mul_assoc (f 0), ← mul_assoc (g 0), hga]; group

private lemma list_ofFn_prod_eq_single {n : ℕ} {G : Type*} [Monoid G] (f : Fin n → G) (i₀ : Fin n)
    (hz : ∀ j : Fin n, j ≠ i₀ → f j = 1) : (List.ofFn f).prod = f i₀ := by
  induction n with
  | zero => exact i₀.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ i₀ with rfl | ⟨j₀, rfl⟩
    · have htail : (List.ofFn fun j : Fin n ↦ f j.succ) = List.replicate n 1 :=
        List.ext_get (by simp) fun k hk1 _ ↦ by
          have hk : k < n := by simpa using hk1
          simpa using hz (Fin.succ ⟨k, hk⟩) (Fin.succ_ne_zero ⟨k, hk⟩)
      rw [htail, List.prod_replicate, one_pow, mul_one]
    · rw [hz 0 (Fin.succ_ne_zero j₀).symm, one_mul]
      exact ih (fun j ↦ f j.succ) j₀ fun j hj ↦ hz j.succ (Fin.succ_inj.ne.mpr hj)

private def commutingFinProdHom {R : Type*} [Ring R] (n : ℕ) (g : Fin n → R → SteinbergGroup R)
    (hg_zero : ∀ i, g i 0 = 1) (hg_add : ∀ i r s, g i r * g i s = g i (r + s))
    (hg_comm : ∀ i j r s, Commute (g i r) (g j s)) :
    Multiplicative (Fin n → R) →* SteinbergGroup R where
  toFun v := (List.ofFn fun i : Fin n ↦ g i (v.toAdd i)).prod
  map_one' := by
    have hones : (List.ofFn fun i : Fin n ↦ g i 0) = List.replicate n 1 :=
      List.ext_get (by simp) fun k hk1 _ ↦ by simp [hg_zero]
    change (List.ofFn fun i : Fin n ↦ g i 0).prod = 1
    rw [hones, List.prod_replicate, one_pow]
  map_mul' u v := by
    change (List.ofFn fun i : Fin n ↦ g i (u.toAdd i + v.toAdd i)).prod = _
    simp_rw [← hg_add]; exact list_ofFn_prod_mul _ _ fun i j ↦ hg_comm i j _ _

private lemma range_commutingFinProdHom {R : Type*} [Ring R] (n : ℕ)
    (g : Fin n → R → SteinbergGroup R)
    (hg_zero : ∀ i, g i 0 = 1) (hg_add : ∀ i r s, g i r * g i s = g i (r + s))
    (hg_comm : ∀ i j r s, Commute (g i r) (g j s)) :
    (commutingFinProdHom n g hg_zero hg_add hg_comm).range =
      Subgroup.closure {x | ∃ (i : Fin n) (r : R), g i r = x} := by
  let H : Subgroup (SteinbergGroup R) := Subgroup.closure {x | ∃ (i : Fin n) (r : R), g i r = x}
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact H.list_prod_mem fun x hx ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact Subgroup.subset_closure ⟨i, v.toAdd i, rfl⟩
  · rw [Subgroup.closure_le]; rintro _ ⟨i, r, rfl⟩
    refine ⟨Multiplicative.ofAdd (fun j : Fin n ↦ if j = i then r else 0), ?_⟩
    change (List.ofFn fun j : Fin n ↦ g j (if j = i then r else 0)).prod = g i r
    rw [list_ofFn_prod_eq_single _ i fun j hji ↦ by simp only [hji, ↓reduceIte, hg_zero]]
    simp only [↓reduceIte]

private lemma coe_list_ofFn_prod_transvectionUnit {R : Type*} [Ring R] {m : Type*}
    [DecidableEq m] [Fintype m] {n : ℕ} (row col : Fin n → m) (hne : ∀ i, row i ≠ col i)
    (hnochain : ∀ i j : Fin n, col i ≠ row j) (v : Fin n → R) :
    (((List.ofFn fun i : Fin n ↦ transvectionUnit (hne i) (v i)).prod : GL m R) : Matrix m m R) =
      1 + ∑ i : Fin n, Matrix.single (row i) (col i) (v i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, Units.val_mul,
      coe_transvectionUnit_eq_one_add_single,
      ih (fun i ↦ row i.succ) (fun i ↦ col i.succ) (fun i ↦ hne i.succ)
        (fun i j ↦ hnochain i.succ j.succ) (fun i ↦ v i.succ)]
    have hmul_zero : Matrix.single (row 0) (col 0) (v 0) *
        ∑ i : Fin n, Matrix.single (row i.succ) (col i.succ) (v i.succ) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ ↦
        Matrix.single_mul_single_of_ne _ _ _ _ (hnochain 0 i.succ) _
    simp only [mul_add, add_mul, mul_one, one_mul, hmul_zero, add_zero, add_assoc]

/-- The subgroup `S_n ≤ St(R)` generated by `{x_{pq}(s) : 0 ≤ p ≠ q < n, s ∈ R}`. -/
def lowerIndexSubgroup (n : ℕ) (R : Type*) [Ring R] : Subgroup (SteinbergGroup R) :=
  Subgroup.closure {x | ∃ (p q : Fin n) (hpq : p ≠ q) (s : R),
    IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s = x}

/-- Explicit subgroup-closure description of `lowerIndexSubgroup`. -/
theorem lowerIndexSubgroup_def (n : ℕ) (R : Type*) [Ring R] :
    lowerIndexSubgroup n R =
      Subgroup.closure {x | ∃ (p q : Fin n) (hpq : p ≠ q) (s : R),
        IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s = x} := (rfl)

/-- Generators `x_{pq}(s)` with `p, q < n` lie in `lowerIndexSubgroup n R`. -/
theorem gen_mem_lowerIndexSubgroup {R : Type*} [Ring R] {n p q : ℕ} (hp : p < n) (hq : q < n)
    (hpq : p ≠ q) (s : R) :
    IndexedSteinbergGroup.gen hpq s ∈ lowerIndexSubgroup n R :=
  Subgroup.subset_closure ⟨⟨p, hp⟩, ⟨q, hq⟩, Fin.ne_of_val_ne hpq, s, rfl⟩

/-- `lowerIndexSubgroup n R` is monotone in `n`. -/
theorem lowerIndexSubgroup_mono (R : Type*) [Ring R] :
    Monotone fun n : ℕ ↦ lowerIndexSubgroup n R := by
  intro m n hmn; dsimp only; rw [lowerIndexSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨p, q, hpq, s, rfl⟩
  exact gen_mem_lowerIndexSubgroup (p.isLt.trans_le hmn) (q.isLt.trans_le hmn)
    (Fin.val_injective.ne hpq) s

/-- The ascending union of `lowerIndexSubgroup n R` over all `n : ℕ` exhausts `SteinbergGroup R`. -/
theorem iSup_lowerIndexSubgroup (R : Type*) [Ring R] :
    (⨆ n : ℕ, lowerIndexSubgroup n R) = ⊤ := by
  rw [eq_top_iff, ← IndexedSteinbergGroup.closure_range_gen, Subgroup.closure_le]
  rintro _ ⟨i, j, hij, r, rfl⟩
  exact Subgroup.mem_iSup_of_mem (max i j + 1)
    (gen_mem_lowerIndexSubgroup (Nat.lt_succ_of_le (le_max_left i j))
      (Nat.lt_succ_of_le (le_max_right i j)) hij r)

/-- Every element of `SteinbergGroup R` lies in `lowerIndexSubgroup n R` for some `n > m`. -/
theorem exists_gt_mem_lowerIndexSubgroup {R : Type*} [Ring R] (z : SteinbergGroup R) (m : ℕ) :
    ∃ n : ℕ, m < n ∧ z ∈ lowerIndexSubgroup n R := by
  have hz : z ∈ ⨆ k : ℕ, lowerIndexSubgroup k R :=
    (iSup_lowerIndexSubgroup R).symm ▸ Subgroup.mem_top z
  obtain ⟨k, hzk⟩ :=
    (Subgroup.mem_iSup_of_directed (lowerIndexSubgroup_mono R).directed_le).mp hz
  exact ⟨max k (m + 1), by omega, lowerIndexSubgroup_mono R (le_max_left k (m + 1)) hzk⟩

/-- The upper column unipotent subgroup `P_n ≤ St(R)` generated by
`{x_{i, n}(r) : 0 ≤ i < n, r ∈ R}`. -/
def upperColSubgroup (n : ℕ) (R : Type*) [Ring R] : Subgroup (SteinbergGroup R) :=
  Subgroup.closure {x | ∃ (i : Fin n) (r : R), IndexedSteinbergGroup.gen i.isLt.ne r = x}

/-- Explicit subgroup-closure description of `upperColSubgroup`. -/
theorem upperColSubgroup_def (n : ℕ) (R : Type*) [Ring R] :
    upperColSubgroup n R =
      Subgroup.closure {x | ∃ (i : Fin n) (r : R), IndexedSteinbergGroup.gen i.isLt.ne r = x} :=
  (rfl)

/-- Generators `x_{i, n}(r)` (`i : Fin n`) belong to `upperColSubgroup n R`. -/
theorem gen_mem_upperColSubgroup {R : Type*} [Ring R] {n : ℕ} (i : Fin n) (r : R) :
    IndexedSteinbergGroup.gen i.isLt.ne r ∈ upperColSubgroup n R :=
  Subgroup.subset_closure ⟨i, r, rfl⟩

/-- Homomorphism `Multiplicative (Fin n → R) →* St(R)` sending `(r_0, …, r_{n-1})` to the commuting
product `∏_{i=0}^{n-1} x_{i, n}(r_i)`. -/
def upperColHom (n : ℕ) (R : Type*) [Ring R] :
    Multiplicative (Fin n → R) →* SteinbergGroup R :=
  commutingFinProdHom n (fun i r ↦ IndexedSteinbergGroup.gen i.isLt.ne r)
    (fun i ↦ IndexedSteinbergGroup.gen_zero i.isLt.ne)
    (fun i r s ↦ IndexedSteinbergGroup.gen_mul_gen i.isLt.ne r s)
    (fun i j r s ↦ IndexedSteinbergGroup.commute_gen i.isLt.ne j.isLt.ne j.isLt.ne' i.isLt.ne r s)

/-- Evaluation of `upperColHom n R` as the ordered product `(List.ofFn …).prod`. -/
@[simp] theorem upperColHom_apply {R : Type*} [Ring R] (n : ℕ) (v : Multiplicative (Fin n → R)) :
    upperColHom n R v =
      (List.ofFn fun i : Fin n ↦ IndexedSteinbergGroup.gen i.isLt.ne (v.toAdd i)).prod := (rfl)

/-- The image of `upperColHom n R` is `upperColSubgroup n R` (`P_n`). -/
theorem range_upperColHom (n : ℕ) (R : Type*) [Ring R] :
    (upperColHom n R).range = upperColSubgroup n R := range_commutingFinProdHom ..

/-- Any two elements of `upperColSubgroup n R` commute in `SteinbergGroup R`. -/
theorem commute_of_mem_upperColSubgroup {R : Type*} [Ring R] {n : ℕ} {x y : SteinbergGroup R}
    (hx : x ∈ upperColSubgroup n R) (hy : y ∈ upperColSubgroup n R) : Commute x y := by
  obtain ⟨u, rfl⟩ := range_upperColHom n R ▸ hx; obtain ⟨v, rfl⟩ := range_upperColHom n R ▸ hy
  exact (Commute.all u v).map (upperColHom n R)

/-- `upperColSubgroup n R` is a commutative group. -/
instance instCommGroupUpperColSubgroup (n : ℕ) (R : Type*) [Ring R] :
    CommGroup (upperColSubgroup n R) :=
  { (upperColSubgroup n R).toGroup with
    mul_comm := fun a b ↦ Subtype.ext (commute_of_mem_upperColSubgroup a.property b.property).eq }

private lemma toStableGL_comp_commutingFinProdHom_injective {R : Type*} [Ring R] {n : ℕ}
    (φ : Multiplicative (Fin n → R) →* SteinbergGroup R)
    (row col : Fin n → Fin (n + 1)) (hne : ∀ i, row i ≠ col i)
    (hnochain : ∀ i j : Fin n, col i ≠ row j)
    (hrow_col_inj : ∀ i j : Fin n, row i = row j ∧ col i = col j → i = j)
    (hmap : ∀ v : Multiplicative (Fin n → R), toStableGL R (φ v) =
      StableGeneralLinearGroup.of R (n + 1)
        (List.ofFn fun i : Fin n ↦ transvectionUnit (hne i) (v.toAdd i)).prod) :
    Function.Injective ((toStableGL R).comp φ) := by
  rw [injective_iff_map_eq_one]; intro v hv
  have hgl : (List.ofFn fun i : Fin n ↦ transvectionUnit (hne i) (v.toAdd i)).prod = 1 :=
    StableGeneralLinearGroup.of_injective (n + 1) (((hmap v).symm.trans hv).trans (map_one _).symm)
  have hmat := congrArg Units.val hgl
  rw [coe_list_ofFn_prod_transvectionUnit row col hne hnochain v.toAdd] at hmat
  apply Multiplicative.toAdd.injective; ext i₀
  have hentry := congr_fun (congr_fun hmat (row i₀)) (col i₀)
  rw [Matrix.add_apply, Matrix.one_apply_ne (hne i₀), zero_add, Matrix.sum_apply,
    Finset.sum_eq_single i₀] at hentry
  · simpa [Matrix.single_apply, Matrix.one_apply_ne (hne i₀)] using hentry
  · intro i _ hi₀; rw [Matrix.single_apply]
    exact ite_eq_right_iff.mpr fun hrc ↦ False.elim (hi₀ (hrow_col_inj i i₀ hrc))
  · exact fun hi₀ ↦ False.elim (hi₀ (Finset.mem_univ i₀))

/-- The composite `Multiplicative (Fin n → R) →* St(R) →* GL(R)` via `upperColHom n R` is
injective. -/
theorem toStableGL_comp_upperColHom_injective (n : ℕ) (R : Type*) [Ring R] :
    Function.Injective ((toStableGL R).comp (upperColHom n R)) :=
  toStableGL_comp_commutingFinProdHom_injective (upperColHom n R) Fin.castSucc
    (fun _ ↦ Fin.last n) Fin.castSucc_ne_last (fun _ j ↦ (Fin.castSucc_ne_last j).symm)
    (fun _ _ h ↦ Fin.castSucc_injective n h.1) fun v ↦ by
      rw [upperColHom_apply, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun i ↦ ?_))
      rw [Function.comp_apply, Function.comp_apply,
        toStableGL_gen_of_lt (M := n + 1) (Nat.lt_succ_of_lt i.isLt) (Nat.lt_succ_self n)]

/-- `SteinbergGroup.toStableGL R` is injective on `upperColSubgroup n R` (`P_n`). -/
theorem injOn_toStableGL_upperColSubgroup (n : ℕ) (R : Type*) [Ring R] :
    Set.InjOn (toStableGL R) (upperColSubgroup n R) := by
  intro x hx y hy hxy
  obtain ⟨u, rfl⟩ := range_upperColHom n R ▸ hx; obtain ⟨v, rfl⟩ := range_upperColHom n R ▸ hy
  exact congrArg (upperColHom n R) (toStableGL_comp_upperColHom_injective n R hxy)

/-- The restriction of `SteinbergGroup.toStableGL R` to `upperColSubgroup n R` is injective. -/
theorem toStableGL_comp_subtype_upperColSubgroup_injective (n : ℕ) (R : Type*) [Ring R] :
    Function.Injective ((toStableGL R).comp (upperColSubgroup n R).subtype) := fun a b hab ↦
  Subtype.ext (injOn_toStableGL_upperColSubgroup n R a.property b.property hab)

private lemma gen_conj_mem_upperColSubgroup {R : Type*} [Ring R] {n : ℕ} {p q : Fin n}
    (hpq : p ≠ q) (s : R) (i : Fin n) (r : R) :
    IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s *
        IndexedSteinbergGroup.gen i.isLt.ne r *
        (IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s)⁻¹ ∈ upperColSubgroup n R := by
  by_cases hqi : q = i
  · subst hqi
    have hconj : IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s *
        IndexedSteinbergGroup.gen q.isLt.ne r *
        (IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s)⁻¹ =
      ⁅IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s,
        IndexedSteinbergGroup.gen q.isLt.ne r⁆ * IndexedSteinbergGroup.gen q.isLt.ne r := by
      rw [commutatorElement_def]; group
    rw [hconj, IndexedSteinbergGroup.commutatorElement_gen (Fin.val_injective.ne hpq)
      q.isLt.ne p.isLt.ne s r]
    exact Subgroup.mul_mem _ (gen_mem_upperColSubgroup p (s * r)) (gen_mem_upperColSubgroup q r)
  · rw [(IndexedSteinbergGroup.commute_gen (Fin.val_injective.ne hpq) i.isLt.ne
      (Fin.val_injective.ne hqi) p.isLt.ne s r).eq, mul_inv_cancel_right]
    exact gen_mem_upperColSubgroup i r

private lemma lowerIndexSubgroup_le_normalizer_closure {R : Type*} [Ring R] {n : ℕ}
    {Y : Set (SteinbergGroup R)}
    (hY : ∀ {p q : Fin n} (hpq : p ≠ q) (s : R), ∀ y ∈ Y,
      IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s * y *
        (IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s)⁻¹ ∈ Subgroup.closure Y) :
    lowerIndexSubgroup n R ≤ Subgroup.normalizer (Subgroup.closure Y : Set (SteinbergGroup R)) := by
  rw [lowerIndexSubgroup_def]
  refine closure_le_normalizer_closure ?_ ?_
  · rintro _ ⟨_, _, hpq, s, rfl⟩ y hy; exact hY hpq s y hy
  · rintro _ ⟨_, _, hpq, s, rfl⟩ y hy
    simpa only [IndexedSteinbergGroup.gen_inv, neg_neg] using hY hpq (-s) y hy

/-- `lowerIndexSubgroup n R` (`S_n`) normalizes `upperColSubgroup n R` (`P_n`). -/
theorem lowerIndexSubgroup_le_normalizer_upperColSubgroup (n : ℕ) (R : Type*) [Ring R] :
    lowerIndexSubgroup n R ≤
      Subgroup.normalizer (upperColSubgroup n R : Set (SteinbergGroup R)) := by
  rw [upperColSubgroup_def]
  refine lowerIndexSubgroup_le_normalizer_closure fun hpq s ↦ ?_
  rintro _ ⟨i, r, rfl⟩; rw [← upperColSubgroup_def]; exact gen_conj_mem_upperColSubgroup hpq s i r

/-- Conjugating an element of `upperColSubgroup n R` by an element of `lowerIndexSubgroup n R`
remains in `upperColSubgroup n R`. -/
theorem conj_mem_upperColSubgroup_of_mem_lowerIndexSubgroup {R : Type*} [Ring R] {n : ℕ}
    {g u : SteinbergGroup R}
    (hg : g ∈ lowerIndexSubgroup n R) (hu : u ∈ upperColSubgroup n R) :
    g * u * g⁻¹ ∈ upperColSubgroup n R :=
  ((Subgroup.mem_normalizer_iff.mp (lowerIndexSubgroup_le_normalizer_upperColSubgroup n R hg)) u).mp
    hu

/-- The lower row unipotent subgroup `Q_n ≤ St(R)` generated by
`{x_{n, j}(r) : 0 ≤ j < n, r ∈ R}`. -/
def lowerRowSubgroup (n : ℕ) (R : Type*) [Ring R] : Subgroup (SteinbergGroup R) :=
  Subgroup.closure {x | ∃ (j : Fin n) (r : R), IndexedSteinbergGroup.gen j.isLt.ne' r = x}

/-- Explicit subgroup-closure description of `lowerRowSubgroup`. -/
theorem lowerRowSubgroup_def (n : ℕ) (R : Type*) [Ring R] :
    lowerRowSubgroup n R =
      Subgroup.closure {x | ∃ (j : Fin n) (r : R), IndexedSteinbergGroup.gen j.isLt.ne' r = x} :=
  (rfl)

/-- Generators `x_{n, j}(r)` (`j : Fin n`) belong to `lowerRowSubgroup n R`. -/
theorem gen_mem_lowerRowSubgroup {R : Type*} [Ring R] {n : ℕ} (j : Fin n) (r : R) :
    IndexedSteinbergGroup.gen j.isLt.ne' r ∈ lowerRowSubgroup n R :=
  Subgroup.subset_closure ⟨j, r, rfl⟩

/-- Homomorphism `Multiplicative (Fin n → R) →* St(R)` sending `(r_0, …, r_{n-1})` to the commuting
product `∏_{j=0}^{n-1} x_{n, j}(r_j)`. -/
def lowerRowHom (n : ℕ) (R : Type*) [Ring R] :
    Multiplicative (Fin n → R) →* SteinbergGroup R :=
  commutingFinProdHom n (fun j r ↦ IndexedSteinbergGroup.gen j.isLt.ne' r)
    (fun j ↦ IndexedSteinbergGroup.gen_zero j.isLt.ne')
    (fun j r s ↦ IndexedSteinbergGroup.gen_mul_gen j.isLt.ne' r s)
    (fun i j r s ↦ IndexedSteinbergGroup.commute_gen i.isLt.ne' j.isLt.ne' i.isLt.ne j.isLt.ne' r s)

/-- Evaluation of `lowerRowHom n R` as the ordered product `(List.ofFn …).prod`. -/
@[simp] theorem lowerRowHom_apply {R : Type*} [Ring R] (n : ℕ) (v : Multiplicative (Fin n → R)) :
    lowerRowHom n R v =
      (List.ofFn fun j : Fin n ↦ IndexedSteinbergGroup.gen j.isLt.ne' (v.toAdd j)).prod := (rfl)

/-- The image of `lowerRowHom n R` is `lowerRowSubgroup n R` (`Q_n`). -/
theorem range_lowerRowHom (n : ℕ) (R : Type*) [Ring R] :
    (lowerRowHom n R).range = lowerRowSubgroup n R := range_commutingFinProdHom ..

/-- Any two elements of `lowerRowSubgroup n R` commute in `SteinbergGroup R`. -/
theorem commute_of_mem_lowerRowSubgroup {R : Type*} [Ring R] {n : ℕ} {x y : SteinbergGroup R}
    (hx : x ∈ lowerRowSubgroup n R) (hy : y ∈ lowerRowSubgroup n R) : Commute x y := by
  obtain ⟨u, rfl⟩ := range_lowerRowHom n R ▸ hx; obtain ⟨v, rfl⟩ := range_lowerRowHom n R ▸ hy
  exact (Commute.all u v).map (lowerRowHom n R)

/-- `lowerRowSubgroup n R` is a commutative group. -/
instance instCommGroupLowerRowSubgroup (n : ℕ) (R : Type*) [Ring R] :
    CommGroup (lowerRowSubgroup n R) :=
  { (lowerRowSubgroup n R).toGroup with
    mul_comm := fun a b ↦ Subtype.ext (commute_of_mem_lowerRowSubgroup a.property b.property).eq }

/-- The composite `Multiplicative (Fin n → R) →* St(R) →* GL(R)` via `lowerRowHom n R` is
injective. -/
theorem toStableGL_comp_lowerRowHom_injective (n : ℕ) (R : Type*) [Ring R] :
    Function.Injective ((toStableGL R).comp (lowerRowHom n R)) :=
  toStableGL_comp_commutingFinProdHom_injective (lowerRowHom n R) (fun _ ↦ Fin.last n)
    Fin.castSucc (fun j ↦ (Fin.castSucc_ne_last j).symm) (fun i _ ↦ Fin.castSucc_ne_last i)
    (fun _ _ h ↦ Fin.castSucc_injective n h.2) fun v ↦ by
      rw [lowerRowHom_apply, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun j ↦ ?_))
      rw [Function.comp_apply, Function.comp_apply,
        toStableGL_gen_of_lt (M := n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_of_lt j.isLt)]

/-- `SteinbergGroup.toStableGL R` is injective on `lowerRowSubgroup n R` (`Q_n`). -/
theorem injOn_toStableGL_lowerRowSubgroup (n : ℕ) (R : Type*) [Ring R] :
    Set.InjOn (toStableGL R) (lowerRowSubgroup n R) := by
  intro x hx y hy hxy
  obtain ⟨u, rfl⟩ := range_lowerRowHom n R ▸ hx; obtain ⟨v, rfl⟩ := range_lowerRowHom n R ▸ hy
  exact congrArg (lowerRowHom n R) (toStableGL_comp_lowerRowHom_injective n R hxy)

/-- The restriction of `SteinbergGroup.toStableGL R` to `lowerRowSubgroup n R` is injective. -/
theorem toStableGL_comp_subtype_lowerRowSubgroup_injective (n : ℕ) (R : Type*) [Ring R] :
    Function.Injective ((toStableGL R).comp (lowerRowSubgroup n R).subtype) := fun a b hab ↦
  Subtype.ext (injOn_toStableGL_lowerRowSubgroup n R a.property b.property hab)

private lemma gen_conj_mem_lowerRowSubgroup {R : Type*} [Ring R] {n : ℕ} {p q : Fin n}
    (hpq : p ≠ q) (s : R) (j : Fin n) (r : R) :
    IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s *
        IndexedSteinbergGroup.gen j.isLt.ne' r *
        (IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s)⁻¹ ∈ lowerRowSubgroup n R := by
  by_cases hpj : p = j
  · subst hpj
    have hconj : IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s *
        IndexedSteinbergGroup.gen p.isLt.ne' r *
        (IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s)⁻¹ =
      ⁅IndexedSteinbergGroup.gen p.isLt.ne' r,
        IndexedSteinbergGroup.gen (Fin.val_injective.ne hpq) s⁆⁻¹ *
        IndexedSteinbergGroup.gen p.isLt.ne' r := by
      rw [← commutatorElement_inv, commutatorElement_def]; group
    rw [hconj, IndexedSteinbergGroup.commutatorElement_gen p.isLt.ne' (Fin.val_injective.ne hpq)
      q.isLt.ne' r s, IndexedSteinbergGroup.gen_inv]
    exact Subgroup.mul_mem _ (gen_mem_lowerRowSubgroup q (-(r * s))) (gen_mem_lowerRowSubgroup p r)
  · rw [(IndexedSteinbergGroup.commute_gen (Fin.val_injective.ne hpq) j.isLt.ne'
      q.isLt.ne (Fin.val_injective.ne hpj) s r).eq, mul_inv_cancel_right]
    exact gen_mem_lowerRowSubgroup j r

/-- `lowerIndexSubgroup n R` (`S_n`) normalizes `lowerRowSubgroup n R` (`Q_n`). -/
theorem lowerIndexSubgroup_le_normalizer_lowerRowSubgroup (n : ℕ) (R : Type*) [Ring R] :
    lowerIndexSubgroup n R ≤
      Subgroup.normalizer (lowerRowSubgroup n R : Set (SteinbergGroup R)) := by
  rw [lowerRowSubgroup_def]
  refine lowerIndexSubgroup_le_normalizer_closure fun hpq s ↦ ?_
  rintro _ ⟨j, r, rfl⟩; rw [← lowerRowSubgroup_def]; exact gen_conj_mem_lowerRowSubgroup hpq s j r

/-- Conjugating an element of `lowerRowSubgroup n R` by an element of `lowerIndexSubgroup n R`
remains in `lowerRowSubgroup n R`. -/
theorem conj_mem_lowerRowSubgroup_of_mem_lowerIndexSubgroup {R : Type*} [Ring R] {n : ℕ}
    {g v : SteinbergGroup R}
    (hg : g ∈ lowerIndexSubgroup n R) (hv : v ∈ lowerRowSubgroup n R) :
    g * v * g⁻¹ ∈ lowerRowSubgroup n R :=
  ((Subgroup.mem_normalizer_iff.mp (lowerIndexSubgroup_le_normalizer_lowerRowSubgroup n R hg)) v).mp
    hv
end UnipotentSubgroups

/-! ## Milnor's centrality theorem -/

/-- **Milnor's Centrality Theorem**: for every associative unital ring `R`, the kernel of
`SteinbergGroup.toStableGL R : St(R) →* GL(R)` coincides with the center of `St(R)`. -/
theorem ker_toStableGL_eq_center (R : Type*) [Ring R] :
    (toStableGL R).ker = Subgroup.center (SteinbergGroup R) := by
  refine le_antisymm ?_ ?_
  · intro z hz; rw [MonoidHom.mem_ker] at hz
    have hcent_top : Subgroup.centralizer ({z} : Set (SteinbergGroup R)) = ⊤ := by
      rw [eq_top_iff, ← IndexedSteinbergGroup.closure_range_gen, Subgroup.closure_le]
      rintro _ ⟨i, j, hij, r, rfl⟩
      obtain ⟨n, hmn, hzn⟩ := exists_gt_mem_lowerIndexSubgroup z (max i j)
      let i' : Fin n := ⟨i, (le_max_left i j).trans_lt hmn⟩
      let j' : Fin n := ⟨j, (le_max_right i j).trans_lt hmn⟩
      let u := IndexedSteinbergGroup.gen i'.isLt.ne r
      let v := IndexedSteinbergGroup.gen j'.isLt.ne' (1 : R)
      have hu : u ∈ upperColSubgroup n R := gen_mem_upperColSubgroup i' r
      have hv : v ∈ lowerRowSubgroup n R := gen_mem_lowerRowSubgroup j' 1
      have hzu : Commute z u := mul_inv_eq_iff_eq_mul.mp <|
        injOn_toStableGL_upperColSubgroup n R
          (conj_mem_upperColSubgroup_of_mem_lowerIndexSubgroup hzn hu) hu (by simp [hz])
      have hzv : Commute z v := mul_inv_eq_iff_eq_mul.mp <|
        injOn_toStableGL_lowerRowSubgroup n R
          (conj_mem_lowerRowSubgroup_of_mem_lowerIndexSubgroup hzn hv) hv (by simp [hz])
      have hgen_eq : IndexedSteinbergGroup.gen hij r = ⁅u, v⁆ := by
        rw [IndexedSteinbergGroup.commutatorElement_gen i'.isLt.ne j'.isLt.ne' hij r 1, mul_one]
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]; intro y hy
      rw [Set.mem_singleton_iff.mp hy, hgen_eq, commutatorElement_def]
      exact (((hzu.mul_right hzv).mul_right hzu.inv_right).mul_right hzv.inv_right).eq
    rw [Subgroup.mem_center_iff]; intro g
    exact (Subgroup.mem_centralizer_iff.mp (hcent_top ▸ Subgroup.mem_top g)
      z (Set.mem_singleton z)).symm
  · intro z hz; rw [MonoidHom.mem_ker]
    obtain ⟨n, A, hA⟩ := StableGeneralLinearGroup.exists_of (toStableGL R z)
    let B : GL (Fin (n + 1)) R := stabilizeGL R (Nat.le_succ n) A
    have hB : StableGeneralLinearGroup.of R (n + 1) B = toStableGL R z :=
      (StableGeneralLinearGroup.of_stabilizeGL (Nat.le_succ n) A).trans hA
    suffices hA1 : A = 1 by rw [← hA, hA1, map_one]
    ext p q
    have hcomm_gl : B * transvectionUnit (Fin.castSucc_ne_last q) 1 =
        transvectionUnit (Fin.castSucc_ne_last q) 1 * B := by
      apply StableGeneralLinearGroup.of_injective (n + 1)
      have hmap := congrArg (toStableGL R) (Subgroup.mem_center_iff.mp hz
        (IndexedSteinbergGroup.gen q.isLt.ne (1 : R))).symm
      rwa [map_mul, map_mul, ← hB,
        toStableGL_gen_of_lt (M := n + 1) (Nat.lt_succ_of_lt q.isLt) (Nat.lt_succ_self n),
        ← map_mul, ← map_mul] at hmap
    let S : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.single q.castSucc (Fin.last n) 1
    have hmat : (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * S =
        S * (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
      have hval := congrArg Units.val hcomm_gl
      simp only [Units.val_mul, coe_transvectionUnit_eq_one_add_single, mul_add, mul_one,
        add_mul, one_mul] at hval
      exact add_left_cancel hval
    have hentry := congr_fun (congr_fun hmat p.castSucc) (Fin.last n)
    have hlhs : ((B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) * S) p.castSucc (Fin.last n) =
        (A : Matrix (Fin n) (Fin n) R) p q := by
      rw [Matrix.mul_apply, Finset.sum_eq_single q.castSucc]
      · simp [B, S, coe_stabilizeGL_apply, p.isLt, q.isLt]
      · intro k _ hkq; simp [S, hkq.symm]
      · exact fun hq ↦ False.elim (hq (Finset.mem_univ _))
    have hrhs : (S * (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R)) p.castSucc (Fin.last n) =
        (1 : Matrix (Fin n) (Fin n) R) p q := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last n)]
      · have hlast : (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) (Fin.last n) = 1 := by
          simp [B, coe_stabilizeGL_apply]
        rw [hlast, mul_one]
        simp [S, Matrix.single_apply, Matrix.one_apply, Fin.castSucc_inj, eq_comm]
      · intro k _ hkn; simp [S, hkn.symm]
      · exact fun hn ↦ False.elim (hn (Finset.mem_univ _))
    exact hlhs.symm.trans (hentry.trans hrhs)
end SteinbergGroup

/-! ## Milnor's `K₂(R)` and central extension properties -/

/-- **Milnor's `K₂` group** of an associative unital ring `R`, defined as the kernel of the
canonical homomorphism `SteinbergGroup.toStableGL R : St(R) →* GL(R)`. -/
abbrev AlgebraicK2 (R : Type*) [Ring R] : Type _ := (SteinbergGroup.toStableGL R).ker
namespace AlgebraicK2

/-- By Milnor's centrality theorem, `AlgebraicK2 R` is a commutative group. -/
instance instCommGroup (R : Type*) [Ring R] : CommGroup (AlgebraicK2 R) :=
  { (SteinbergGroup.toStableGL R).ker.toGroup with
    mul_comm := fun a b ↦ Subtype.ext <|
      Subgroup.mem_center_iff.mp (SteinbergGroup.ker_toStableGL_eq_center R ▸ b.property) a.val }

/-- Over a subsingleton ring, `AlgebraicK2 R` is trivial. -/
instance instSubsingleton (R : Type*) [Ring R] [Subsingleton R] : Subsingleton (AlgebraicK2 R) :=
  inferInstance

/-- Canonical injective inclusion homomorphism `K₂(R) →* St(R)`. -/
def subtype (R : Type*) [Ring R] : AlgebraicK2 R →* SteinbergGroup R :=
  (SteinbergGroup.toStableGL R).ker.subtype

/-- Evaluation of `AlgebraicK2.subtype R` as the underlying element in `SteinbergGroup R`. -/
@[simp] theorem subtype_apply {R : Type*} [Ring R] (x : AlgebraicK2 R) : subtype R x = x.val :=
  (rfl)

/-- `AlgebraicK2.subtype R` is injective. -/
theorem subtype_injective (R : Type*) [Ring R] : Function.Injective (subtype R) :=
  Subtype.val_injective

/-- The image of `AlgebraicK2.subtype R` in `SteinbergGroup R` is `ker(toStableGL R)`. -/
@[simp] theorem range_subtype (R : Type*) [Ring R] :
    (subtype R).range = (SteinbergGroup.toStableGL R).ker := Subgroup.range_subtype _

/-- By Milnor's centrality theorem, the image of `AlgebraicK2.subtype R` equals the center of
`SteinbergGroup R`. -/
theorem range_subtype_eq_center (R : Type*) [Ring R] :
    (subtype R).range = Subgroup.center (SteinbergGroup R) :=
  (range_subtype R).trans (SteinbergGroup.ker_toStableGL_eq_center R)

/-- Every element of `AlgebraicK2 R` maps into the center of `SteinbergGroup R`. -/
theorem subtype_mem_center {R : Type*} [Ring R] (x : AlgebraicK2 R) :
    subtype R x ∈ Subgroup.center (SteinbergGroup R) :=
  SteinbergGroup.ker_toStableGL_eq_center R ▸ x.property

/-- Exactness at `St(R)` of the central extension `1 → K₂(R) → St(R) → E(R) → 1`: the kernel of
the surjective projection `St(R) →* (toStableGL R).range` equals the image of `subtype R`. -/
theorem ker_rangeRestrict_eq_range_subtype (R : Type*) [Ring R] :
    (SteinbergGroup.toStableGL R).rangeRestrict.ker = (subtype R).range := by
  ext x; rw [range_subtype, MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff]; rfl
section Map
variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

/-- Covariant functoriality `K₂(f) : K₂(R) →* K₂(S)` induced by a unital ring homomorphism
`f : R →+* S`. -/
def map (f : R →+* S) : AlgebraicK2 R →* AlgebraicK2 S where
  toFun x := ⟨SteinbergGroup.map f x.val, by
    rw [MonoidHom.mem_ker, SteinbergGroup.toStableGL_map, MonoidHom.mem_ker.mp x.property, map_one]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)

/-- `AlgebraicK2.map f` intertwines `AlgebraicK2.subtype` with `SteinbergGroup.map f`. -/
@[simp] theorem subtype_map (f : R →+* S) (x : AlgebraicK2 R) :
    (map f x).val = SteinbergGroup.map f x.val := (rfl)

/-- `AlgebraicK2.map` sends the identity ring homomorphism to the identity group homomorphism. -/
@[simp] theorem map_id : map (RingHom.id R) = MonoidHom.id (AlgebraicK2 R) := by ext x; simp

/-- `AlgebraicK2.map` respects composition of ring homomorphisms. -/
theorem map_comp (f : R →+* S) (g : S →+* T) : map (g.comp f) = (map g).comp (map f) := by
  ext x; simp

/-- Applying `AlgebraicK2.map f` followed by `map g` agrees with `map (g.comp f)`. -/
@[simp] theorem map_map (f : R →+* S) (g : S →+* T) (x : AlgebraicK2 R) :
    map g (map f x) = map (g.comp f) x := by rw [map_comp, MonoidHom.comp_apply]
end Map
end AlgebraicK2

/-! ## Product additivity of `St` and `K₂` -/
namespace SteinbergGroup
section Prod

private def inlNonUnital (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] : R₁ →ₙ+* R₁ × R₂ where
  toFun r₁ := (r₁, 0)
  map_mul' _ _ := Prod.ext rfl (zero_mul 0).symm
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm

private def inrNonUnital (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] : R₂ →ₙ+* R₁ × R₂ where
  toFun r₂ := (0, r₂)
  map_mul' _ _ := Prod.ext (zero_mul 0).symm rfl
  map_zero' := rfl
  map_add' _ _ := Prod.ext (add_zero 0).symm rfl

/-- Non-unital first-coordinate inclusion homomorphism `St(R₁) →* St(R₁ × R₂)` sending
`x_{ij}(r₁)` to `x_{ij}(r₁, 0)`. -/
def inl (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] : SteinbergGroup R₁ →* SteinbergGroup (R₁ × R₂) :=
  IndexedSteinbergGroup.mapNonUnital (inlNonUnital R₁ R₂)

/-- Non-unital second-coordinate inclusion homomorphism `St(R₂) →* St(R₁ × R₂)` sending
`x_{kl}(r₂)` to `x_{kl}(0, r₂)`. -/
def inr (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] : SteinbergGroup R₂ →* SteinbergGroup (R₁ × R₂) :=
  IndexedSteinbergGroup.mapNonUnital (inrNonUnital R₁ R₂)

/-- `SteinbergGroup.inl` sends `gen hij r₁` to `gen hij (r₁, 0)`. -/
@[simp] theorem inl_gen {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] {i j : ℕ} (hij : i ≠ j) (r₁ : R₁) :
    inl R₁ R₂ (IndexedSteinbergGroup.gen hij r₁) = IndexedSteinbergGroup.gen hij (r₁, 0) :=
  IndexedSteinbergGroup.mapNonUnital_gen (inlNonUnital R₁ R₂) hij r₁

/-- `SteinbergGroup.inr` sends `gen hkl r₂` to `gen hkl (0, r₂)`. -/
@[simp] theorem inr_gen {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] {k l : ℕ} (hkl : k ≠ l) (r₂ : R₂) :
    inr R₁ R₂ (IndexedSteinbergGroup.gen hkl r₂) = IndexedSteinbergGroup.gen hkl (0, r₂) :=
  IndexedSteinbergGroup.mapNonUnital_gen (inrNonUnital R₁ R₂) hkl r₂

private lemma commute_gen_of_mul_eq_zero {R : Type*} [Ring R] {a b c d : ℕ} (hab : a ≠ b)
    (hcd : c ≠ d) (hnot : ¬(b = c ∧ a = d)) {x y : R} (hxy : x * y = 0) (hyx : y * x = 0) :
    Commute (IndexedSteinbergGroup.gen hab x) (IndexedSteinbergGroup.gen hcd y) := by
  by_cases hbc : b = c
  · have had : a ≠ d := fun h ↦ hnot ⟨hbc, h⟩
    subst hbc
    refine commutatorElement_eq_one_iff_commute.mp ?_
    rw [IndexedSteinbergGroup.commutatorElement_gen hab hcd had, hxy,
      IndexedSteinbergGroup.gen_zero]
  · by_cases had : a = d
    · have hcb : c ≠ b := Ne.symm hbc
      subst had
      refine (commutatorElement_eq_one_iff_commute.mp ?_).symm
      rw [IndexedSteinbergGroup.commutatorElement_gen hcd hab hcb, hyx,
        IndexedSteinbergGroup.gen_zero]
    · exact IndexedSteinbergGroup.commute_gen hab hcd hbc had x y

/-- Every first-coordinate Steinberg generator `x_{ij}(r₁, 0)` commutes with every
second-coordinate generator `x_{kl}(0, r₂)` in `SteinbergGroup (R₁ × R₂)`. -/
theorem commute_gen_inl_inr {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] {i j k l : ℕ}
    (hij : i ≠ j) (hkl : k ≠ l) (r₁ : R₁) (r₂ : R₂) :
    Commute (IndexedSteinbergGroup.gen hij ((r₁, 0) : R₁ × R₂))
      (IndexedSteinbergGroup.gen hkl ((0, r₂) : R₁ × R₂)) := by
  let m := max (max i j) (max k l) + 1
  have him : i ≠ m := by omega
  have hmj : m ≠ j := by omega
  have hsplit : IndexedSteinbergGroup.gen hij ((r₁, 0) : R₁ × R₂) =
      ⁅IndexedSteinbergGroup.gen him ((r₁, 0) : R₁ × R₂),
        IndexedSteinbergGroup.gen hmj ((1, 0) : R₁ × R₂)⁆ := by
    rw [IndexedSteinbergGroup.commutatorElement_gen him hmj hij (r₁, 0) (1, 0)]
    exact congrArg _ (Prod.ext (mul_one r₁).symm (zero_mul 0).symm)
  have hc1 := commute_gen_of_mul_eq_zero (x := ((r₁, 0) : R₁ × R₂)) (y := (0, r₂)) him hkl
    (by omega) (Prod.ext (mul_zero r₁) (zero_mul r₂)) (Prod.ext (zero_mul r₁) (mul_zero r₂))
  have hc2 := commute_gen_of_mul_eq_zero (x := ((1, 0) : R₁ × R₂)) (y := (0, r₂)) hmj hkl
    (by omega) (Prod.ext (mul_zero 1) (zero_mul r₂)) (Prod.ext (zero_mul 1) (mul_zero r₂))
  rw [hsplit, commutatorElement_def]
  exact ((hc1.mul_left hc2).mul_left hc1.inv_left).mul_left hc2.inv_left

private lemma commute_hom_of_gen {S : Type*} [Ring S] {G : Type*} [Group G]
    (φ : SteinbergGroup S →* G) (g : G)
    (hgen : ∀ {i j : ℕ} (hij : i ≠ j) (s : S), Commute g (φ (IndexedSteinbergGroup.gen hij s)))
    (y : SteinbergGroup S) : Commute g (φ y) := by
  have htop : (Subgroup.centralizer ({g} : Set G)).comap φ = ⊤ := by
    rw [eq_top_iff, ← IndexedSteinbergGroup.closure_range_gen, Subgroup.closure_le]
    rintro _ ⟨i, j, hij, s, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
    intro a ha; rw [Set.mem_singleton_iff.mp ha]; exact (hgen hij s).eq
  have hy : y ∈ (Subgroup.centralizer ({g} : Set G)).comap φ := htop ▸ Subgroup.mem_top y
  exact Subgroup.mem_centralizer_iff.mp hy g (Set.mem_singleton g)

/-- The coordinate inclusions `SteinbergGroup.inl` and `SteinbergGroup.inr` have commuting images
in `SteinbergGroup (R₁ × R₂)`. -/
theorem commute_inl_inr {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (x₁ : SteinbergGroup R₁) (x₂ : SteinbergGroup R₂) :
    Commute (inl R₁ R₂ x₁) (inr R₁ R₂ x₂) := by
  refine (commute_hom_of_gen (inl R₁ R₂) (inr R₁ R₂ x₂) (fun hij r₁ ↦ ?_) x₁).symm
  rw [inl_gen]
  exact (commute_hom_of_gen (inr R₁ R₂) _
    (fun hkl r₂ ↦ by rw [inr_gen]; exact commute_gen_inl_inr hij hkl r₁ r₂) x₂).symm

/-- Canonical group isomorphism `(St(π₁), St(π₂)) : St(R₁ × R₂) ≃* St(R₁) × St(R₂)`. -/
def prodEquiv (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] :
    SteinbergGroup (R₁ × R₂) ≃* SteinbergGroup R₁ × SteinbergGroup R₂ :=
  MonoidHom.toMulEquiv
    ((map (RingHom.fst R₁ R₂)).prod (map (RingHom.snd R₁ R₂)))
    ((inl R₁ R₂).noncommCoprod (inr R₁ R₂) commute_inl_inr)
    (by
      ext i j hij ⟨r₁, r₂⟩
      simp only [MonoidHom.comp_apply, MonoidHom.prod_apply, map_gen, RingHom.coe_fst,
        RingHom.coe_snd, MonoidHom.noncommCoprod_apply, inl_gen, inr_gen,
        IndexedSteinbergGroup.gen_mul_gen, MonoidHom.id_apply]
      exact congrArg _ (Prod.ext (add_zero r₁) (zero_add r₂)))
    (MonoidHom.ext fun ⟨x₁, x₂⟩ ↦ by
      have h1 : ((map (RingHom.fst R₁ R₂)).prod (map (RingHom.snd R₁ R₂))).comp (inl R₁ R₂) =
          MonoidHom.inl (SteinbergGroup R₁) (SteinbergGroup R₂) :=
        IndexedSteinbergGroup.hom_ext fun hij r₁ ↦ by simp [RingHom.coe_fst, RingHom.coe_snd]
      have h2 : ((map (RingHom.fst R₁ R₂)).prod (map (RingHom.snd R₁ R₂))).comp (inr R₁ R₂) =
          MonoidHom.inr (SteinbergGroup R₁) (SteinbergGroup R₂) :=
        IndexedSteinbergGroup.hom_ext fun hkl r₂ ↦ by simp [RingHom.coe_fst, RingHom.coe_snd]
      simp only [MonoidHom.comp_apply, MonoidHom.noncommCoprod_apply, map_mul, MonoidHom.id_apply]
      have hx₁ := DFunLike.congr_fun h1 x₁
      have hx₂ := DFunLike.congr_fun h2 x₂
      simp only [MonoidHom.comp_apply, MonoidHom.inl_apply, MonoidHom.inr_apply] at hx₁ hx₂
      rw [hx₁, hx₂]; simp)

/-- Evaluation of `SteinbergGroup.prodEquiv` as `(St(π₁), St(π₂))`. -/
@[simp] theorem prodEquiv_apply {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] (x : SteinbergGroup (R₁ × R₂)) :
    prodEquiv R₁ R₂ x = (map (RingHom.fst R₁ R₂) x, map (RingHom.snd R₁ R₂) x) := (rfl)

/-- Evaluation of `(SteinbergGroup.prodEquiv R₁ R₂).symm` on `(x₁, x₂)`. -/
@[simp] theorem prodEquiv_symm_apply {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (p : SteinbergGroup R₁ × SteinbergGroup R₂) :
    (prodEquiv R₁ R₂).symm p = inl R₁ R₂ p.1 * inr R₁ R₂ p.2 := by simp [prodEquiv]
end Prod
end SteinbergGroup
namespace AlgebraicK2
section Prod

private lemma symm_mem_ker {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (p : AlgebraicK2 R₁ × AlgebraicK2 R₂) :
    (SteinbergGroup.prodEquiv R₁ R₂).symm (p.1.val, p.2.val) ∈
      (SteinbergGroup.toStableGL (R₁ × R₂)).ker := by
  let z := (SteinbergGroup.prodEquiv R₁ R₂).symm (p.1.val, p.2.val)
  have hz_prod : SteinbergGroup.prodEquiv R₁ R₂ z = (p.1.val, p.2.val) :=
    MulEquiv.apply_symm_apply _ _
  have hz1 : SteinbergGroup.map (RingHom.fst R₁ R₂) z = p.1.val := congrArg Prod.fst hz_prod
  have hz2 : SteinbergGroup.map (RingHom.snd R₁ R₂) z = p.2.val := congrArg Prod.snd hz_prod
  rw [MonoidHom.mem_ker]
  apply (PaperLib.Algebra.KTheory.StableGeneralLinearGroup.prodEquiv R₁ R₂).injective
  rw [map_one, PaperLib.Algebra.KTheory.StableGeneralLinearGroup.prodEquiv_apply,
    ← SteinbergGroup.toStableGL_map, ← SteinbergGroup.toStableGL_map, hz1, hz2,
    MonoidHom.mem_ker.mp p.1.property, MonoidHom.mem_ker.mp p.2.property, Prod.mk_one_one]

/-- Canonical group isomorphism `(K₂(π₁), K₂(π₂)) : K₂(R₁ × R₂) ≃* K₂(R₁) × K₂(R₂)`. -/
def prodEquiv (R₁ R₂ : Type*) [Ring R₁] [Ring R₂] :
    AlgebraicK2 (R₁ × R₂) ≃* AlgebraicK2 R₁ × AlgebraicK2 R₂ :=
  MonoidHom.toMulEquiv
    ((map (RingHom.fst R₁ R₂)).prod (map (RingHom.snd R₁ R₂)))
    { toFun := fun p ↦ ⟨(SteinbergGroup.prodEquiv R₁ R₂).symm (p.1.val, p.2.val), symm_mem_ker p⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun p q ↦ Subtype.ext (map_mul (SteinbergGroup.prodEquiv R₁ R₂).symm
        (p.1.val, p.2.val) (q.1.val, q.2.val)) }
    (by
      ext x
      change (SteinbergGroup.prodEquiv R₁ R₂).symm (SteinbergGroup.prodEquiv R₁ R₂ x.val) = x.val
      exact MulEquiv.symm_apply_apply _ x.val)
    (MonoidHom.ext fun p ↦ by
      have hz := MulEquiv.apply_symm_apply (SteinbergGroup.prodEquiv R₁ R₂) (p.1.val, p.2.val)
      ext : 1 <;> apply Subtype.ext
      · exact congrArg Prod.fst hz
      · exact congrArg Prod.snd hz)

/-- Evaluation of `AlgebraicK2.prodEquiv` as `(K₂(π₁), K₂(π₂))`. -/
@[simp] theorem prodEquiv_apply {R₁ R₂ : Type*} [Ring R₁] [Ring R₂] (x : AlgebraicK2 (R₁ × R₂)) :
    prodEquiv R₁ R₂ x = (map (RingHom.fst R₁ R₂) x, map (RingHom.snd R₁ R₂) x) := (rfl)

/-- Underlying Steinberg element of `(AlgebraicK2.prodEquiv R₁ R₂).symm p`. -/
@[simp] theorem subtype_prodEquiv_symm {R₁ R₂ : Type*} [Ring R₁] [Ring R₂]
    (p : AlgebraicK2 R₁ × AlgebraicK2 R₂) :
    ((prodEquiv R₁ R₂).symm p).val =
      SteinbergGroup.inl R₁ R₂ p.1.val * SteinbergGroup.inr R₁ R₂ p.2.val := by simp [prodEquiv]
end Prod
end AlgebraicK2
end PaperLib.Algebra.KTheory
