module

public import PaperLib.Combinatorics.CubicalComplex.Basic
public import PaperLib.Geometry.Metric.MedianCubeCompletion.Gate
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.Linearity
public import Mathlib.Data.ZMod.Basic

import TauCeti.GroupTheory.Abelianization.Basic
import TauCeti.GroupTheory.Coxeter.Dihedral
import TauCeti.GroupTheory.Coxeter.Matsumoto
import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
import TauCeti.GroupTheory.Coxeter.Parabolic.Product
import TauCeti.GroupTheory.Coxeter.StrongExchange

/-!
# Left-Inversion Median Embedding and Clique Parabolics of Right-Angled Coxeter Groups

For any simple graph `Γ : SimpleGraph V`, this module establishes the abelianization isomorphism
`Abelianization W(Γ) ≃* Multiplicative (V → ZMod 2)`, abelianization injectivity on clique
parabolic subgroups `W_S`, and the boolean left-inversion embedding of
`W(Γ) = Γ.RightAngledCoxeterGroup` as a median cube set in `{t // IsReflection t} → Bool`.

## Main declarations

- `SimpleGraph.racgAbelianization`, `SimpleGraph.racgAbelianizationEquiv`,
  `SimpleGraph.natCard_abelianization_racg`: canonical abelianization homomorphism and isomorphism
  `Abelianization W(Γ) ≃* Multiplicative (V → ZMod 2)` with cardinality `2 ^ |V|`.
- `SimpleGraph.isClique_leftDescentSet`, `SimpleGraph.isClique_rightDescentSet`: distinct
  left/right descents of any element of `W(Γ)` form a clique in `Γ`.
- `SimpleGraph.injOn_racgAbelianization_parabolic`, `SimpleGraph.cliqueParabolicEquiv`:
  injectivity of `racgAbelianization` on `W_S` and bijection `W_S ≃ (S → Bool)`.
- `SimpleGraph.racgInversionBool`, `SimpleGraph.racgInversionBool_injective`,
  `SimpleGraph.isMedianCubeSet_range_racgInversionBool`: the left-inversion embedding into
  `{t // IsReflection t} → Bool` and proof that its range is a
  `PaperLib.CubicalComplex.IsMedianCubeSet`.
-/

public section

noncomputable section

open Set TauCeti

namespace SimpleGraph

section ParabolicCliques

variable {V : Type*} (Γ : SimpleGraph V)

/-- Canonical abelianization homomorphism `W(Γ) →* Multiplicative (V → ZMod 2)` sending each
simple reflection `racgSimple v` to the indicator basis vector at `v`. -/
@[expose] def racgAbelianization :
    Γ.RightAngledCoxeterGroup →* Multiplicative (V → ZMod 2) := by
  classical
  exact Γ.racgLift
    (fun v ↦ Multiplicative.ofAdd (fun w ↦ if w = v then (1 : ZMod 2) else 0))
    (fun v ↦ by
      rw [← ofAdd_add, ofAdd_eq_one]
      ext w
      by_cases h : w = v
      · simp [h, (by decide : (1 : ZMod 2) + 1 = 0)]
      · simp [h])
    (fun {_ _} _ ↦ Commute.all _ _)

/-- On a simple reflection `Γ.racgSimple v`, `Γ.racgAbelianization` evaluates to the indicator
function at `v`. -/
@[simp]
theorem racgAbelianization_racgSimple [DecidableEq V] (v w : V) :
    Multiplicative.toAdd (Γ.racgAbelianization (Γ.racgSimple v)) w =
      if w = v then (1 : ZMod 2) else 0 := by
  classical
  rw [racgAbelianization, Γ.racgLift_racgSimple]
  · simp [toAdd_ofAdd]
  · exact fun {_ _} _ ↦ Commute.all _ _

/-- For a finite graph `Γ : SimpleGraph V`, the abelianization of `Γ.RightAngledCoxeterGroup` is
canonically isomorphic to `Multiplicative (V → ZMod 2)`. -/
def racgAbelianizationEquiv [Fintype V] :
    Group.Abelianization Γ.RightAngledCoxeterGroup ≃* Multiplicative (V → ZMod 2) := by
  classical
  have hsq_of : ∀ v : V, (Group.Abelianization.of (Γ.racgSimple v)) ^ 2 = 1 := fun v ↦ by
    rw [← map_pow, Γ.racgSimple_sq, map_one]
  have hadd : ∀ (x : Group.Abelianization Γ.RightAngledCoxeterGroup), x ^ 2 = 1 →
      ∀ a b : ZMod 2, x ^ (a + b).val = x ^ a.val * x ^ b.val := by
    intro x hx a b
    have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
    · simp
    · simp
    · simp
    · simp [show ((1 : ZMod 2) + 1) = 0 by decide,
        ZMod.val_one, ← pow_two, hx]
  let invHom : Multiplicative (V → ZMod 2) →* Group.Abelianization Γ.RightAngledCoxeterGroup :=
    { toFun := fun f ↦
        ∏ v : V, (Group.Abelianization.of (Γ.racgSimple v)) ^ (Multiplicative.toAdd f v).val
      map_one' := by simp
      map_mul' := fun f g ↦ by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        simp only [toAdd_mul, Pi.add_apply]
        exact hadd (Group.Abelianization.of (Γ.racgSimple v)) (hsq_of v) _ _ }
  let fwdHom : Group.Abelianization Γ.RightAngledCoxeterGroup →* Multiplicative (V → ZMod 2) :=
    Group.Abelianization.lift Γ.racgAbelianization
  refine
    { toFun := fwdHom
      invFun := invHom
      left_inv := fun x ↦ ?_
      right_inv := fun f ↦ ?_
      map_mul' := fwdHom.map_mul }
  · change (invHom.comp fwdHom) x = x
    suffices h : invHom.comp fwdHom = MonoidHom.id _ from DFunLike.congr_fun h x
    apply Group.Abelianization.hom_ext
    apply Γ.racg_hom_ext
    intro v
    change invHom (fwdHom (Group.Abelianization.of (Γ.racgSimple v))) =
      Group.Abelianization.of (Γ.racgSimple v)
    simp only [fwdHom, Group.Abelianization.lift_apply_of, invHom, MonoidHom.coe_mk, OneHom.coe_mk]
    have hval : ∀ w : V,
        (Multiplicative.toAdd (Γ.racgAbelianization (Γ.racgSimple v)) w).val =
          if w = v then 1 else 0 := fun w ↦ by
      rw [Γ.racgAbelianization_racgSimple]
      by_cases hw : w = v
      · simp [hw]; rfl
      · simp [hw]
    have hterm : ∀ w ∈ Finset.univ,
        (Group.Abelianization.of (Γ.racgSimple w)) ^
            (Multiplicative.toAdd (Γ.racgAbelianization (Γ.racgSimple v)) w).val =
          if w = v then Group.Abelianization.of (Γ.racgSimple v) else 1 := fun w _ ↦ by
      rw [hval w]
      split_ifs with hw
      · subst hw; simp
      · simp
    rw [Finset.prod_congr rfl hterm, Finset.prod_ite_eq']
    simp
  · refine Multiplicative.toAdd.injective (funext fun w ↦ ?_)
    change Multiplicative.toAdd (fwdHom (invHom f)) w = Multiplicative.toAdd f w
    simp only [invHom, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, map_pow, fwdHom,
      toAdd_prod, Finset.sum_apply]
    have hterm : ∀ v ∈ Finset.univ,
        Multiplicative.toAdd ((Group.Abelianization.lift Γ.racgAbelianization)
            (Group.Abelianization.of (Γ.racgSimple v)) ^ (Multiplicative.toAdd f v).val) w =
          if v = w then Multiplicative.toAdd f v else 0 := fun v _ ↦ by
      rw [Group.Abelianization.lift_apply_of, toAdd_pow, Pi.smul_apply,
        Γ.racgAbelianization_racgSimple]
      by_cases hvw : v = w
      · subst hvw
        have hfin2 : ∀ z : ZMod 2, z.val • (1 : ZMod 2) = z := by decide
        simp [hfin2]
      · simp [Ne.symm hvw, hvw]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp

/-- Cardinality of `Abelianization Γ.RightAngledCoxeterGroup` for a finite graph `Γ`. -/
theorem natCard_abelianization_racg [Finite V] :
    Nat.card (Group.Abelianization Γ.RightAngledCoxeterGroup) = 2 ^ Nat.card V := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_congr (Γ.racgAbelianizationEquiv.toEquiv)]
  change Nat.card (V → ZMod 2) = 2 ^ Nat.card V
  rw [Nat.card_fun, Nat.card_zmod]

private lemma adj_of_isLeftDescent_pair {w : Γ.RightAngledCoxeterGroup} {i j : V} (hne : i ≠ j)
    (hi : Γ.rightAngledCoxeterSystem.IsLeftDescent w i)
    (hj : Γ.rightAngledCoxeterSystem.IsLeftDescent w j) : Γ.Adj i j := by
  by_contra hnot
  obtain ⟨x, _, hx, hxi, hxj, _, _⟩ :=
    Γ.rightAngledCoxeterSystem.exists_mem_parabolic_pair_mul_of_isLeftDescent_pair hi hj
  have hord : orderOf (Γ.rightAngledCoxeterSystem.simple i *
      Γ.rightAngledCoxeterSystem.simple j) = 0 := by
    rw [Γ.rightAngledCoxeterSystem.orderOf_simple_mul_simple]
    exact Γ.rightAngledCoxeterMatrix_apply_of_not_adj hne hnot
  have hlen := Γ.rightAngledCoxeterSystem.length_eq_orderOf_of_isLeftDescent_pair hx hxi hxj
  rw [CoxeterSystem.isLeftDescent_iff] at hxi
  omega

/-- Distinct left descents of any element `w : W(Γ)` are adjacent in `Γ`, so the left descent
set of `w` is a clique in `Γ`. -/
theorem isClique_leftDescentSet (w : Γ.RightAngledCoxeterGroup) :
    Γ.IsClique {v : V | Γ.rightAngledCoxeterSystem.IsLeftDescent w v} :=
  fun _ hi _ hj hne ↦ Γ.adj_of_isLeftDescent_pair hne hi hj

/-- Distinct right descents of any element `w : W(Γ)` are adjacent in `Γ`, so the right descent
set of `w` is a clique in `Γ`. -/
theorem isClique_rightDescentSet (w : Γ.RightAngledCoxeterGroup) :
    Γ.IsClique {v : V | Γ.rightAngledCoxeterSystem.IsRightDescent w v} := by
  intro _ hi _ hj hne
  rw [Set.mem_ofPred_eq, ← Γ.rightAngledCoxeterSystem.isLeftDescent_inv_iff] at hi hj
  exact Γ.adj_of_isLeftDescent_pair hne hi hj

/-- Commuting product of simple reflections indexed by a clique `T : Finset V`. -/
@[expose] def racgProd (T : Finset V) (hT : Γ.IsClique (T : Set V)) :
    Γ.RightAngledCoxeterGroup :=
  T.noncommProd Γ.racgSimple fun _ hu _ hv huv ↦ Γ.commute_racgSimple_of_adj (hT hu hv huv)

@[simp]
theorem racgProd_empty (h : Γ.IsClique ((∅ : Finset V) : Set V)) :
    Γ.racgProd ∅ h = 1 :=
  Finset.noncommProd_empty _ _

theorem racgProd_insert [DecidableEq V] {a : V} {T : Finset V} (ha : a ∉ T)
    (h : Γ.IsClique ((insert a T : Finset V) : Set V))
    (hT : Γ.IsClique (T : Set V)) :
    Γ.racgProd (insert a T) h = Γ.racgSimple a * Γ.racgProd T hT :=
  Finset.noncommProd_insert_of_notMem T a Γ.racgSimple _ ha

theorem racgProd_mem_parabolic {T S : Finset V} (hT : Γ.IsClique (T : Set V))
    (hTS : (T : Set V) ⊆ S) :
    Γ.racgProd T hT ∈ Γ.rightAngledCoxeterSystem.parabolic (S : Set V) :=
  Subgroup.noncommProd_mem _ _ fun v hv ↦ by
    rw [Γ.racgSimple_def]
    exact Γ.rightAngledCoxeterSystem.simple_mem_parabolic (hTS (Finset.mem_coe.mpr hv))

theorem exists_finset_prod_of_mem_parabolic {S : Set V} (hS : Γ.IsClique S)
    {x : Γ.RightAngledCoxeterGroup} (hx : x ∈ Γ.rightAngledCoxeterSystem.parabolic S) :
    ∃ (T : Finset V), (T : Set V) ⊆ S ∧ ∃ (hT : Γ.IsClique (T : Set V)),
      x = Γ.racgProd T hT := by
  classical
  obtain ⟨ω, hωS, rfl⟩ := Γ.rightAngledCoxeterSystem.exists_wordProd_eq_of_mem_parabolic hx
  induction ω with
  | nil =>
    exact ⟨∅, by simp, by simp, by rw [CoxeterSystem.wordProd_nil, racgProd_empty]⟩
  | cons a t ih =>
    have ht := Γ.rightAngledCoxeterSystem.wordProd_mem_parabolic
      fun c hc ↦ hωS c (List.mem_cons_of_mem a hc)
    obtain ⟨T, hTS, hT, hTeq⟩ := ih (fun c hc ↦ hωS c (List.mem_cons_of_mem a hc)) ht
    have haS : a ∈ S := hωS a List.mem_cons_self
    by_cases haT : a ∈ T
    · have hTS' : ((T.erase a : Finset V) : Set V) ⊆ S :=
        Set.Subset.trans (by simp) hTS
      have hTe : Γ.IsClique ((T.erase a : Finset V) : Set V) :=
        fun _ hu _ hv huv ↦ hT (by simp_all) (by simp_all) huv
      refine ⟨T.erase a, hTS', hTe, ?_⟩
      have hTins : Γ.IsClique ((insert a (T.erase a) : Finset V) : Set V) := by
        simpa [Finset.insert_erase haT] using hT
      have heq1 : Γ.racgProd T hT = Γ.racgProd (insert a (T.erase a)) hTins := by
        simp only [racgProd, Finset.insert_erase haT]
      rw [CoxeterSystem.wordProd_cons, ← Γ.racgSimple_def, hTeq, heq1,
        racgProd_insert Γ (Finset.notMem_erase a T) hTins hTe, ← mul_assoc,
        Γ.racgSimple_mul_self, one_mul]
    · have hTS' : ((insert a T : Finset V) : Set V) ⊆ S := by
        rw [Finset.coe_insert]; exact Set.insert_subset haS hTS
      have hTins : Γ.IsClique ((insert a T : Finset V) : Set V) :=
        fun _ hu _ hv huv ↦ hS (hTS' hu) (hTS' hv) huv
      refine ⟨insert a T, hTS', hTins, ?_⟩
      rw [CoxeterSystem.wordProd_cons, ← Γ.racgSimple_def, hTeq,
        racgProd_insert Γ haT hTins hT]

@[simp]
theorem racgAbelianization_racgProd [DecidableEq V] {T : Finset V}
    (hT : Γ.IsClique (T : Set V)) (v : V) :
    Multiplicative.toAdd (Γ.racgAbelianization (Γ.racgProd T hT)) v =
      if v ∈ T then (1 : ZMod 2) else 0 := by
  classical
  induction T using Finset.induction with
  | empty => simp [racgProd_empty]
  | insert a s ha ih =>
    have hs : Γ.IsClique (s : Set V) :=
      fun _ hu _ hv huv ↦ hT (by simp [hu]) (by simp [hv]) huv
    rw [racgProd_insert Γ ha hT hs, map_mul, toAdd_mul, Pi.add_apply,
      Γ.racgAbelianization_racgSimple, ih hs]
    by_cases hva : v = a
    · subst a; simp [ha]
    · simp [hva]

/-- Every element of a clique parabolic subgroup `W_S` maps injectively under `Γ.racgAbelianization`
onto functions supported in `S`. -/
theorem injOn_racgAbelianization_parabolic {S : Set V} (hS : Γ.IsClique S) :
    Set.InjOn Γ.racgAbelianization (Γ.rightAngledCoxeterSystem.parabolic S : Set
      Γ.RightAngledCoxeterGroup) := by
  classical
  intro x hx y hy hxy
  have hmem := (Γ.rightAngledCoxeterSystem.parabolic S).mul_mem
    ((Γ.rightAngledCoxeterSystem.parabolic S).inv_mem hx) hy
  obtain ⟨T, -, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hmem
  by_contra hne
  have hTne : T.Nonempty := by
    by_contra hTe
    obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hTe
    rw [racgProd_empty] at hTeq
    exact hne (inv_mul_eq_one.mp hTeq)
  obtain ⟨v, hvT⟩ := hTne
  have h0 : Multiplicative.toAdd (Γ.racgAbelianization (x⁻¹ * y)) v = 0 := by
    rw [map_mul, map_inv, hxy, inv_mul_cancel, toAdd_one, Pi.zero_apply]
  rw [hTeq, racgAbelianization_racgProd Γ hT v] at h0
  simp [hvT] at h0

/-- Equivalence between a clique parabolic subgroup `W_S` and `S → Bool`. -/
def cliqueParabolicEquiv {S : Finset V} (hS : Γ.IsClique (S : Set V)) :
    Γ.rightAngledCoxeterSystem.parabolic (S : Set V) ≃ (S → Bool) := by
  classical
  refine Equiv.ofBijective
    (fun x v ↦ decide (Multiplicative.toAdd (Γ.racgAbelianization x.val) v.val = 1)) ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨Tx, hxS, hTx, hxeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS x.property
    obtain ⟨Ty, hyS, hTy, hyeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS y.property
    have hxy' : Γ.racgAbelianization x.val = Γ.racgAbelianization y.val := by
      apply Multiplicative.toAdd.injective
      ext v
      by_cases hv : v ∈ S
      · have hdec := congr_fun hxy ⟨v, hv⟩
        simp only [decide_eq_decide] at hdec
        exact (by decide : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b) _ _ hdec
      · have h1 : v ∉ Tx := fun h ↦ hv (hxS h)
        have h2 : v ∉ Ty := fun h ↦ hv (hyS h)
        have hax := racgAbelianization_racgProd Γ hTx v
        have hay := racgAbelianization_racgProd Γ hTy v
        rw [← hxeq] at hax; rw [← hyeq] at hay
        rw [hax, hay]
        simp [h1, h2]
    exact Subtype.ext (Γ.injOn_racgAbelianization_parabolic hS x.property y.property hxy')
  · intro f
    let T : Finset V := S.filter (fun v ↦ ∃ h : v ∈ S, f ⟨v, h⟩ = true)
    have hTS : (T : Set V) ⊆ S := fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    have hT : Γ.IsClique (T : Set V) := fun _ hu _ hv huv ↦ hS (hTS hu) (hTS hv) huv
    refine ⟨⟨Γ.racgProd T hT, Γ.racgProd_mem_parabolic hT hTS⟩, funext fun ⟨v, hv⟩ ↦ ?_⟩
    change decide (Multiplicative.toAdd (Γ.racgAbelianization (Γ.racgProd T hT)) v = 1) =
      f ⟨v, hv⟩
    rw [racgAbelianization_racgProd]
    by_cases hvT : v ∈ T
    · simp [hvT, (Finset.mem_filter.mp hvT).2.2]
    · have hf : f ⟨v, hv⟩ = false := by
        cases hfv : f ⟨v, hv⟩
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨hv, hv, hfv⟩) hvT
      simp [hvT, hf]

end ParabolicCliques

section InversionMedian

variable {V : Type*} (Γ : SimpleGraph V)

/-- Boolean left-inversion coordinate map `W(Γ) → ({t // IsReflection t} → Bool)` embedding
`W(Γ)` as a median cube set. -/
@[expose] def racgInversionBool (w : Γ.RightAngledCoxeterGroup) :
    {t : Γ.RightAngledCoxeterGroup // Γ.rightAngledCoxeterSystem.IsReflection t} → Bool :=
  fun t ↦ @decide (Γ.rightAngledCoxeterSystem.IsLeftInversion w t.val) (Classical.propDecidable _)

/-- Definitional evaluation of `Γ.racgInversionBool`. -/
theorem racgInversionBool_apply (w : Γ.RightAngledCoxeterGroup)
    (t : {t : Γ.RightAngledCoxeterGroup // Γ.rightAngledCoxeterSystem.IsReflection t}) :
    Γ.racgInversionBool w t =
      @decide (Γ.rightAngledCoxeterSystem.IsLeftInversion w t.val) (Classical.propDecidable _) :=
  rfl

@[simp] theorem racgInversionBool_eq_true_iff (w : Γ.RightAngledCoxeterGroup)
    (t : {t : Γ.RightAngledCoxeterGroup // Γ.rightAngledCoxeterSystem.IsReflection t}) :
    Γ.racgInversionBool w t = true ↔ Γ.rightAngledCoxeterSystem.IsLeftInversion w t.val := by
  simp [racgInversionBool_apply]

@[simp] theorem racgInversionBool_eq_false_iff (w : Γ.RightAngledCoxeterGroup)
    (t : {t : Γ.RightAngledCoxeterGroup // Γ.rightAngledCoxeterSystem.IsReflection t}) :
    Γ.racgInversionBool w t = false ↔ ¬ Γ.rightAngledCoxeterSystem.IsLeftInversion w t.val := by
  simp [racgInversionBool_apply]

private lemma isLeftInversion_simple_mul_iff (i : V) (z t : Γ.RightAngledCoxeterGroup) :
    Γ.rightAngledCoxeterSystem.IsLeftInversion (Γ.racgSimple i * z) t ↔
      (t = Γ.racgSimple i ∧ ¬ Γ.rightAngledCoxeterSystem.IsLeftInversion z (Γ.racgSimple i)) ∨
        (t ≠ Γ.racgSimple i ∧
          Γ.rightAngledCoxeterSystem.IsLeftInversion z (Γ.racgSimple i * t * Γ.racgSimple i)) := by
  have haux : ∀ u : Γ.RightAngledCoxeterGroup, ¬ Γ.rightAngledCoxeterSystem.IsLeftDescent u i →
      ∀ r : Γ.RightAngledCoxeterGroup,
        Γ.rightAngledCoxeterSystem.IsLeftInversion (Γ.racgSimple i * u) r ↔
          r = Γ.racgSimple i ∨
            Γ.rightAngledCoxeterSystem.IsLeftInversion u (Γ.racgSimple i * r * Γ.racgSimple i) := by
    intro u hui r
    obtain ⟨ω, hω, rfl⟩ := Γ.rightAngledCoxeterSystem.exists_isReduced u
    have hred : Γ.rightAngledCoxeterSystem.IsReduced (i :: ω) := by
      rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_cons,
        Γ.rightAngledCoxeterSystem.not_isLeftDescent_iff.mp hui, List.length_cons, hω.eq]
    rw [← Γ.rightAngledCoxeterSystem.mem_leftInvSeq_iff_isLeftInversion hω,
      Γ.racgSimple_def, ← CoxeterSystem.wordProd_cons,
      ← Γ.rightAngledCoxeterSystem.mem_leftInvSeq_iff_isLeftInversion hred,
      CoxeterSystem.leftInvSeq, List.mem_cons, List.mem_map]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      simpa [MulAut.conj_apply, mul_assoc] using ha
    · intro ha
      refine ⟨Γ.rightAngledCoxeterSystem.simple i * r * Γ.rightAngledCoxeterSystem.simple i, ha,
        ?_⟩
      simp [MulAut.conj_apply, mul_assoc]
  by_cases hiz : Γ.rightAngledCoxeterSystem.IsLeftDescent z i
  · have hiz' : ¬ Γ.rightAngledCoxeterSystem.IsLeftDescent (Γ.racgSimple i * z) i := by
      rw [Γ.racgSimple_def]
      exact Γ.rightAngledCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.mp hiz
    have hsi : Γ.rightAngledCoxeterSystem.IsLeftInversion z (Γ.racgSimple i) := by
      rwa [Γ.racgSimple_def, CoxeterSystem.isLeftInversion_simple_iff_isLeftDescent]
    by_cases ht : t = Γ.racgSimple i
    · subst t
      have hnsi : ¬ Γ.rightAngledCoxeterSystem.IsLeftInversion
          (Γ.racgSimple i * z) (Γ.racgSimple i) := by
        rw [Γ.racgSimple_def, CoxeterSystem.isLeftInversion_simple_iff_isLeftDescent,
          ← Γ.racgSimple_def]
        exact hiz'
      simp [hsi, hnsi]
    · simp only [ht, false_and, false_or, ne_eq, not_false_eq_true, true_and]
      have hconj := haux (Γ.racgSimple i * z) hiz' (Γ.racgSimple i * t * Γ.racgSimple i)
      rw [← mul_assoc, Γ.racgSimple_mul_self, one_mul] at hconj
      have hne : Γ.racgSimple i * t * Γ.racgSimple i ≠ Γ.racgSimple i := fun heq ↦ ht <| by
        have h1 := congrArg (fun x ↦ Γ.racgSimple i * x * Γ.racgSimple i) heq
        simp only [mul_assoc, Γ.racgSimple_mul_self, mul_one] at h1
        rw [← mul_assoc, Γ.racgSimple_mul_self, one_mul] at h1
        exact (by simpa using h1 : t = Γ.racgSimple i)
      have hsimp : Γ.racgSimple i * (Γ.racgSimple i * t * Γ.racgSimple i) * Γ.racgSimple i = t := by
        calc Γ.racgSimple i * (Γ.racgSimple i * t * Γ.racgSimple i) * Γ.racgSimple i
            = (Γ.racgSimple i * Γ.racgSimple i) * t * (Γ.racgSimple i * Γ.racgSimple i) := by
                simp only [mul_assoc]
          _ = t := by simp [Γ.racgSimple_mul_self]
      rw [hsimp] at hconj
      tauto
  · have h := haux z hiz t
    have hsi : ¬ Γ.rightAngledCoxeterSystem.IsLeftInversion z (Γ.racgSimple i) := by
      rwa [Γ.racgSimple_def, CoxeterSystem.isLeftInversion_simple_iff_isLeftDescent]
    by_cases ht : t = Γ.racgSimple i
    · subst t; simp [h, hsi]
    · simp [ht, h]

/-- Conjugating a reflection by `w⁻¹` yields a reflection. -/
lemma isReflection_conj_inv {w t : Γ.RightAngledCoxeterGroup}
    (ht : Γ.rightAngledCoxeterSystem.IsReflection t) :
    Γ.rightAngledCoxeterSystem.IsReflection (w⁻¹ * t * w) := by
  simpa using ht.conj w⁻¹

/-- Multiplication law for `Γ.racgInversionBool`. -/
theorem racgInversionBool_mul (u z : Γ.RightAngledCoxeterGroup)
    (t : {t : Γ.RightAngledCoxeterGroup // Γ.rightAngledCoxeterSystem.IsReflection t}) :
    Γ.racgInversionBool (u * z) t =
      xor (Γ.racgInversionBool u t)
        (Γ.racgInversionBool z ⟨u⁻¹ * t.val * u, Γ.isReflection_conj_inv t.property⟩) := by
  classical
  induction u using Γ.rightAngledCoxeterSystem.simple_induction generalizing z t with
  | one =>
    simp [racgInversionBool_apply, CoxeterSystem.IsLeftInversion]
  | simple i =>
    rw [← Γ.racgSimple_def]
    simp only [racgInversionBool_apply, Γ.isLeftInversion_simple_mul_iff, Γ.racgSimple_inv]
    by_cases hti : t.val = Γ.racgSimple i
    · simp [hti, CoxeterSystem.isLeftInversion_simple_iff_isLeftDescent, Γ.racgSimple_def,
        Γ.rightAngledCoxeterSystem.isLeftDescent_iff]
    · have hnin : ¬ Γ.rightAngledCoxeterSystem.IsLeftInversion (Γ.racgSimple i) t.val := by
        intro hinv
        have hlen := hinv.2
        rw [Γ.racgSimple_def, CoxeterSystem.length_simple] at hlen
        have h0 : Γ.rightAngledCoxeterSystem.length (t.val * Γ.racgSimple i) = 0 := by
          rw [Γ.racgSimple_def]
          omega
        rw [CoxeterSystem.length_eq_zero_iff] at h0
        exact hti ((mul_eq_one_iff_eq_inv.mp h0).trans (Γ.racgSimple_inv i))
      simp [hti, hnin]
  | mul u₁ u₂ ih₁ ih₂ =>
    rw [mul_assoc, ih₁, ih₂, ← Bool.xor_assoc, ← ih₁ u₂ t]
    congr 2
    ext1
    simp [mul_assoc]

/-- `Γ.racgInversionBool` is injective on `W(Γ)`. -/
theorem racgInversionBool_injective : Function.Injective Γ.racgInversionBool := by
  classical
  intro u v huv
  by_contra hne
  have huv' : u⁻¹ * v ≠ 1 := fun h ↦ hne (inv_mul_eq_one.mp h)
  obtain ⟨s, hs⟩ := Γ.rightAngledCoxeterSystem.exists_leftDescent_of_ne_one huv'
  have ht : Γ.rightAngledCoxeterSystem.IsReflection (u * Γ.racgSimple s * u⁻¹) := by
    rw [Γ.racgSimple_def]
    exact (Γ.rightAngledCoxeterSystem.isReflection_simple s).conj u
  have h1 := congr_fun huv ⟨u * Γ.racgSimple s * u⁻¹, ht⟩
  rw [show v = u * (u⁻¹ * v) by group, Γ.racgInversionBool_mul u (u⁻¹ * v)] at h1
  have hconj : u⁻¹ * (u * Γ.racgSimple s * u⁻¹) * u = Γ.racgSimple s := by group
  have h2 : Γ.racgInversionBool (u⁻¹ * v) ⟨u⁻¹ * (u * Γ.racgSimple s * u⁻¹) * u,
      Γ.isReflection_conj_inv ht⟩ = true := by
    rw [racgInversionBool_apply, decide_eq_true_eq]
    dsimp only
    rw [hconj, Γ.racgSimple_def, CoxeterSystem.isLeftInversion_simple_iff_isLeftDescent]
    exact hs
  rw [h2] at h1
  cases hbu : Γ.racgInversionBool u ⟨u * Γ.racgSimple s * u⁻¹, ht⟩ <;> simp [hbu] at h1

private lemma eq_of_geometricRepresentation_single_eq_neg {t : Γ.RightAngledCoxeterGroup}
    {a b : V}
    (h : Γ.rightAngledCoxeterSystem.geometricRepresentation t (Finsupp.single a 1) =
      -Finsupp.single b 1) : a = b := by
  classical
  have hts : t * Γ.racgSimple a * t⁻¹ = Γ.racgSimple b := by
    apply Γ.rightAngledCoxeterSystem.geometricRepresentation_injective
    refine LinearMap.ext fun y ↦ ?_
    have hrep : Γ.rightAngledCoxeterSystem.geometricRepresentation t
        (Γ.rightAngledCoxeterSystem.geometricRepresentation t⁻¹ y) = y := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, Γ.racgSimple_def,
      Γ.rightAngledCoxeterSystem.geometricRepresentation_simple,
      CoxeterMatrix.geometricReflection_apply, map_sub, map_smul, hrep,
      ← Γ.rightAngledCoxeterSystem.geometricForm_geometricRepresentation t, h, hrep,
      Γ.racgSimple_def, Γ.rightAngledCoxeterSystem.geometricRepresentation_simple,
      CoxeterMatrix.geometricReflection_apply]
    simp only [map_neg, LinearMap.neg_apply, mul_neg, smul_neg, neg_smul, neg_neg]
  have hab := congrArg (fun x ↦ Multiplicative.toAdd (Γ.racgAbelianization x) a) hts
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, Pi.add_apply, Pi.neg_apply,
    Γ.racgAbelianization_racgSimple, ↓reduceIte] at hab
  by_contra hne
  simp only [ite_eq_right hne] at hab
  have hzero : Multiplicative.toAdd (Γ.racgAbelianization t) a + 1 +
      -Multiplicative.toAdd (Γ.racgAbelianization t) a = 1 := by
    abel
  rw [hzero] at hab
  exact absurd hab (by decide)

private lemma isLeftDescent_conj_simple_of_isLeftDescent {t : Γ.RightAngledCoxeterGroup}
    (ht : Γ.rightAngledCoxeterSystem.IsReflection t) {s₀ a : V} (hne : a ≠ s₀)
    (hts₀ : Γ.rightAngledCoxeterSystem.IsLeftDescent t s₀)
    (hta : Γ.rightAngledCoxeterSystem.IsLeftDescent t a) :
    Γ.rightAngledCoxeterSystem.IsLeftDescent (Γ.racgSimple s₀ * t * Γ.racgSimple s₀) a := by
  have hadj : Γ.Adj s₀ a := Γ.isClique_leftDescentSet t hts₀ hta (Ne.symm hne)
  have hinv_conj : (Γ.racgSimple s₀ * t * Γ.racgSimple s₀)⁻¹ =
      Γ.racgSimple s₀ * t * Γ.racgSimple s₀ := by
    rw [mul_inv_rev, mul_inv_rev, Γ.racgSimple_inv, ht.inv, mul_assoc]
  rw [← CoxeterSystem.isRightDescent_inv_iff, hinv_conj,
    ← Γ.rightAngledCoxeterSystem.geometricRepresentation_single_neg_iff]
  have htaR : Γ.rightAngledCoxeterSystem.IsRightDescent t a := by
    rwa [← ht.inv, CoxeterSystem.isRightDescent_inv_iff]
  have hneg : Γ.rightAngledCoxeterSystem.geometricRepresentation t (Finsupp.single a 1) < 0 :=
    (Γ.rightAngledCoxeterSystem.geometricRepresentation_single_neg_iff t a).mpr htaR
  have hroot : -Γ.rightAngledCoxeterSystem.geometricRepresentation t (Finsupp.single a 1) ∈
      Γ.rightAngledCoxeterSystem.geometricRoots := by
    rw [CoxeterSystem.neg_mem_geometricRoots_iff, CoxeterSystem.mem_geometricRoots]
    exact ⟨t, a, rfl⟩
  have hne_s₀ : -Γ.rightAngledCoxeterSystem.geometricRepresentation t (Finsupp.single a 1) ≠
      Finsupp.single s₀ 1 := fun heq ↦
    hne (Γ.eq_of_geometricRepresentation_single_eq_neg (neg_eq_iff_eq_neg.mp heq))
  have hpos_ref : 0 < Γ.rightAngledCoxeterMatrix.geometricReflection s₀
      (-Γ.rightAngledCoxeterSystem.geometricRepresentation t (Finsupp.single a 1)) :=
    Γ.rightAngledCoxeterSystem.geometricReflection_pos_of_mem_geometricRoots hroot
      (neg_pos.mpr hneg) hne_s₀
  have hfix : Γ.rightAngledCoxeterMatrix.geometricReflection s₀ (Finsupp.single a 1) =
      Finsupp.single a 1 := by
    rw [CoxeterMatrix.geometricReflection_apply, CoxeterMatrix.geometricForm_single_single,
      Γ.rightAngledCoxeterMatrix_apply_of_adj hadj]
    norm_num [Real.cos_pi_div_two]
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, Γ.racgSimple_def,
    Γ.rightAngledCoxeterSystem.geometricRepresentation_simple, hfix]
  simpa [map_neg] using neg_lt_zero.mpr hpos_ref

private lemma takeWhile_append_eq {α : Type*} (p : α → Bool) (l₁ l₂ : List α) :
    (l₁ ++ l₂).takeWhile p =
      if ∀ x ∈ l₁, p x = true then l₁ ++ l₂.takeWhile p else l₁.takeWhile p := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
    cases hpx : p x
    · simp [hpx]
    · simp only [List.cons_append, List.takeWhile_cons, hpx, ↓reduceIte, List.mem_cons,
        forall_eq_or_imp, true_and, ih]
      split_ifs <;> rfl

private lemma braidEquivalent_takeWhile_mem {M : CoxeterMatrix V}
    (hM : ∀ u v : V, u ≠ v → M u v = 2 ∨ M u v = 0)
    [DecidableEq V] {s₀ a : V} (hnM : M s₀ a ≠ 2)
    {ω₁ ω₂ : List V} (h : CoxeterSystem.BraidEquivalent M ω₁ ω₂) :
    a ∈ ω₁.takeWhile (fun x ↦ decide (x ≠ s₀)) ↔
      a ∈ ω₂.takeWhile (fun x ↦ decide (x ≠ s₀)) := by
  have step : ∀ {u v : List V}, CoxeterSystem.IsBraidMove M u v →
      (a ∈ u.takeWhile (fun x ↦ decide (x ≠ s₀)) →
        a ∈ v.takeWhile (fun x ↦ decide (x ≠ s₀))) := by
    intro u v huv ha
    rcases huv with ⟨pre, suf, i, j⟩
    by_cases hij : i = j
    · subst j; exact ha
    rcases hM i j hij with h2 | h0
    · have hji : M j i = 2 := (M.symmetric i j).symm.trans h2
      have hbi : CoxeterSystem.braidWord M i j = [i, j] := by
        simp [CoxeterSystem.braidWord, h2, CoxeterSystem.alternatingWord]
      have hbj : CoxeterSystem.braidWord M j i = [j, i] := by
        simp [CoxeterSystem.braidWord, hji, CoxeterSystem.alternatingWord]
      rw [hbi] at ha; rw [hbj]
      rw [List.append_assoc, takeWhile_append_eq] at ha ⊢
      split_ifs at ha ⊢ with hpre
      · rw [List.mem_append] at ha ⊢
        rcases ha with ha | ha
        · exact Or.inl ha
        · right
          rw [List.cons_append, List.cons_append, List.nil_append] at ha ⊢
          by_cases his : i = s₀
          · subst i
            simp at ha
          · by_cases hjs : j = s₀
            · subst j
              have hia : i ≠ a := fun hia ↦ hnM (hia ▸ hji)
              simp only [List.takeWhile_cons] at ha ⊢
              split_ifs at ha ⊢ <;> simp_all
            · simp only [List.takeWhile_cons] at ha ⊢
              split_ifs at ha ⊢ <;> simp_all [or_comm, or_left_comm]
      · exact ha
    · have hji : M j i = 0 := (M.symmetric i j).symm.trans h0
      simpa [CoxeterSystem.braidWord, h0, hji, CoxeterSystem.alternatingWord] using ha
  exact CoxeterSystem.BraidEquivalent.induction_on
    (P := fun ω₁ ω₂ ↦ a ∈ ω₁.takeWhile (fun x ↦ decide (x ≠ s₀)) ↔
      a ∈ ω₂.takeWhile (fun x ↦ decide (x ≠ s₀)))
    h (fun m ↦ ⟨step m, step m.symm⟩) (fun _ ↦ Iff.rfl) (fun h ↦ h.symm) (fun h₁ h₂ ↦ h₁.trans h₂)

private lemma adj_of_commute_of_isLeftDescent {t : Γ.RightAngledCoxeterGroup}
    (ht : Γ.rightAngledCoxeterSystem.IsReflection t) {s₀ a : V}
    (hcomm : Γ.racgSimple s₀ * t = t * Γ.racgSimple s₀)
    (hts₀ : ¬ Γ.rightAngledCoxeterSystem.IsLeftDescent t s₀)
    (hta : Γ.rightAngledCoxeterSystem.IsLeftDescent t a) : Γ.Adj s₀ a := by
  classical
  have hne : a ≠ s₀ := fun h ↦ hts₀ (h ▸ hta)
  by_contra hnot
  obtain ⟨ω₁, hω₁, hprod₁⟩ := Γ.rightAngledCoxeterSystem.exists_isReduced (Γ.racgSimple a * t)
  have hprod_t : Γ.rightAngledCoxeterSystem.wordProd (a :: ω₁) = t := by
    rw [CoxeterSystem.wordProd_cons, ← Γ.racgSimple_def, ← hprod₁, ← mul_assoc,
      Γ.racgSimple_mul_self, one_mul]
  have hred_t : Γ.rightAngledCoxeterSystem.IsReduced (a :: ω₁) := by
    rw [CoxeterSystem.IsReduced, hprod_t, List.length_cons]
    have hlt := Γ.rightAngledCoxeterSystem.isLeftDescent_iff.mp hta
    rw [← Γ.racgSimple_def, hprod₁, hω₁.eq] at hlt
    exact hlt.symm
  have hlen_t : Γ.rightAngledCoxeterSystem.length t = (a :: ω₁).length :=
    hprod_t ▸ hred_t.eq
  have hredL : Γ.rightAngledCoxeterSystem.IsReduced (s₀ :: a :: ω₁) := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_cons, hprod_t,
      Γ.rightAngledCoxeterSystem.not_isLeftDescent_iff.mp hts₀, List.length_cons, hlen_t]
  have hts₀R : ¬ Γ.rightAngledCoxeterSystem.IsRightDescent t s₀ := by
    rwa [← ht.inv, CoxeterSystem.isRightDescent_inv_iff]
  have hredR : Γ.rightAngledCoxeterSystem.IsReduced ((a :: ω₁) ++ [s₀]) := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_append, hprod_t,
      CoxeterSystem.wordProd_singleton,
      Γ.rightAngledCoxeterSystem.not_isRightDescent_iff.mp hts₀R,
      List.length_append, List.length_singleton, hlen_t]
  have hprod_eq : Γ.rightAngledCoxeterSystem.wordProd (s₀ :: a :: ω₁) =
      Γ.rightAngledCoxeterSystem.wordProd ((a :: ω₁) ++ [s₀]) := by
    rw [CoxeterSystem.wordProd_cons, hprod_t, CoxeterSystem.wordProd_append, hprod_t,
      CoxeterSystem.wordProd_singleton, ← Γ.racgSimple_def, hcomm]
  have hbraid := braidEquivalent_of_isReduced_wordProd_eq Γ.rightAngledCoxeterSystem
    hredL hredR hprod_eq
  have hM : ∀ u v : V, u ≠ v →
      Γ.rightAngledCoxeterMatrix u v = 2 ∨ Γ.rightAngledCoxeterMatrix u v = 0 := by
    intro u v huv
    by_cases hadj : Γ.Adj u v
    · exact Or.inl (Γ.rightAngledCoxeterMatrix_apply_of_adj hadj)
    · exact Or.inr (Γ.rightAngledCoxeterMatrix_apply_of_not_adj huv hadj)
  have hnM : Γ.rightAngledCoxeterMatrix s₀ a ≠ 2 := by
    rw [Γ.rightAngledCoxeterMatrix_apply_of_not_adj (Ne.symm hne) hnot]
    decide
  have heqv := braidEquivalent_takeWhile_mem hM hnM hbraid
  have hL : ¬ a ∈ (s₀ :: a :: ω₁).takeWhile (fun x ↦ decide (x ≠ s₀)) := by simp
  have hR : a ∈ ((a :: ω₁) ++ [s₀]).takeWhile (fun x ↦ decide (x ≠ s₀)) := by
    simp [hne]
  exact absurd (heqv.mpr hR) hL

private lemma isLeftDescent_of_isLeftInversion :
    ∀ n : ℕ, ∀ v t : Γ.RightAngledCoxeterGroup, Γ.rightAngledCoxeterSystem.length v = n →
      Γ.rightAngledCoxeterSystem.IsLeftInversion v t →
      ∀ a : V, Γ.rightAngledCoxeterSystem.IsLeftDescent t a →
      Γ.rightAngledCoxeterSystem.IsLeftDescent v a := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v t hlen hvt a hta
    have hvne : v ≠ 1 := by
      rintro rfl
      have := hvt.2
      simp at this
    obtain ⟨s₀, hs₀⟩ := Γ.rightAngledCoxeterSystem.exists_leftDescent_of_ne_one hvne
    let u := Γ.rightAngledCoxeterSystem.simple s₀ * v
    have hulen : Γ.rightAngledCoxeterSystem.length u < n := by
      have h1 := Γ.rightAngledCoxeterSystem.isLeftDescent_iff.mp hs₀
      dsimp only [u]; omega
    have hus₀ : ¬ Γ.rightAngledCoxeterSystem.IsLeftDescent u s₀ :=
      Γ.rightAngledCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.mp hs₀
    have hvu : v = Γ.racgSimple s₀ * u := by
      simp [u, Γ.racgSimple_def, ← mul_assoc]
    by_cases hts : t = Γ.racgSimple s₀
    · rw [hts] at hta
      have has₀ : a = s₀ := by
        by_contra hne
        have h1 := Γ.rightAngledCoxeterSystem.isLeftDescent_iff.mp hta
        rw [← Γ.racgSimple_def] at h1
        have h2 : Γ.rightAngledCoxeterSystem.length (Γ.racgSimple a * Γ.racgSimple s₀) = 0 := by
          have hs1 : Γ.rightAngledCoxeterSystem.length (Γ.racgSimple s₀) = 1 := by
            rw [Γ.racgSimple_def, CoxeterSystem.length_simple]
          omega
        rw [CoxeterSystem.length_eq_zero_iff] at h2
        exact hne (Γ.racgSimple_injective ((mul_eq_one_iff_eq_inv.mp h2).trans
          (Γ.racgSimple_inv s₀)))
      rwa [has₀]
    · have ht' : Γ.rightAngledCoxeterSystem.IsLeftInversion u
          (Γ.racgSimple s₀ * t * Γ.racgSimple s₀) := by
        rw [hvu, Γ.isLeftInversion_simple_mul_iff] at hvt
        exact (hvt.resolve_left fun h ↦ hts h.1).2
      have hfinish : ∀ (hadj : Γ.Adj s₀ a),
          Γ.rightAngledCoxeterSystem.IsLeftDescent u a →
          Γ.rightAngledCoxeterSystem.IsLeftDescent v a := by
        intro hadj hau
        rw [hvu, Γ.rightAngledCoxeterSystem.isLeftDescent_iff, ← Γ.racgSimple_def]
        rw [Γ.rightAngledCoxeterSystem.isLeftDescent_iff, ← Γ.racgSimple_def] at hau
        have hcomm := (Γ.commute_racgSimple_of_adj hadj.symm).eq
        have hle1 := Γ.rightAngledCoxeterSystem.length_mul_le (Γ.racgSimple s₀)
          (Γ.racgSimple a * u)
        have hle2 := Γ.rightAngledCoxeterSystem.length_mul_le (Γ.racgSimple a)
          (Γ.racgSimple s₀ * (Γ.racgSimple a * u))
        have h1 : Γ.rightAngledCoxeterSystem.length (Γ.racgSimple s₀) = 1 := by
          rw [Γ.racgSimple_def, CoxeterSystem.length_simple]
        have h2 : Γ.rightAngledCoxeterSystem.length (Γ.racgSimple a) = 1 := by
          rw [Γ.racgSimple_def, CoxeterSystem.length_simple]
        have h3 : Γ.rightAngledCoxeterSystem.length (Γ.racgSimple s₀ * u) =
            Γ.rightAngledCoxeterSystem.length u + 1 := by
          rw [Γ.racgSimple_def, Γ.rightAngledCoxeterSystem.not_isLeftDescent_iff.mp hus₀]
        have heq1 : Γ.racgSimple a * (Γ.racgSimple s₀ * u) =
            Γ.racgSimple s₀ * (Γ.racgSimple a * u) := by
          rw [← mul_assoc, hcomm, mul_assoc]
        have heq2 : Γ.racgSimple a * (Γ.racgSimple s₀ * (Γ.racgSimple a * u)) =
            Γ.racgSimple s₀ * u := by
          rw [← heq1, ← mul_assoc, Γ.racgSimple_mul_self, one_mul]
        rw [heq2] at hle2
        rw [heq1]
        omega
      by_cases hts₀ : Γ.rightAngledCoxeterSystem.IsLeftDescent t s₀
      · by_cases has₀ : a = s₀
        · rwa [has₀]
        · exact hfinish (Γ.isClique_leftDescentSet t hts₀ hta (Ne.symm has₀))
            (ih _ hulen u (Γ.racgSimple s₀ * t * Γ.racgSimple s₀) rfl ht' a
              (Γ.isLeftDescent_conj_simple_of_isLeftDescent hvt.1 has₀ hts₀ hta))
      · have hcomm : Γ.racgSimple s₀ * t = t * Γ.racgSimple s₀ := by
          by_cases hR : Γ.rightAngledCoxeterSystem.IsRightDescent (Γ.racgSimple s₀ * t) s₀
          · obtain ⟨ω, hω, rfl⟩ := Γ.rightAngledCoxeterSystem.exists_isReduced t
            have hred : Γ.rightAngledCoxeterSystem.IsReduced (s₀ :: ω) := by
              rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_cons,
                Γ.rightAngledCoxeterSystem.not_isLeftDescent_iff.mp hts₀, List.length_cons,
                hω.eq]
            have hR' : Γ.rightAngledCoxeterSystem.IsRightDescent
                (Γ.rightAngledCoxeterSystem.wordProd (s₀ :: ω)) s₀ := by
              simpa [Γ.racgSimple_def, CoxeterSystem.wordProd_cons] using hR
            obtain ⟨j, hj, hje, _⟩ :=
              Γ.rightAngledCoxeterSystem.exchangeCondition_right hred hR'
            cases j with
            | zero =>
              simp only [List.eraseIdx_zero, List.tail_cons, CoxeterSystem.wordProd_cons,
                ← Γ.racgSimple_def] at hje
              calc Γ.racgSimple s₀ * Γ.rightAngledCoxeterSystem.wordProd ω
                  = (Γ.racgSimple s₀ * Γ.rightAngledCoxeterSystem.wordProd ω * Γ.racgSimple s₀) *
                      Γ.racgSimple s₀ := by rw [mul_assoc, Γ.racgSimple_mul_self, mul_one]
                _ = Γ.rightAngledCoxeterSystem.wordProd ω * Γ.racgSimple s₀ := by rw [hje]
            | succ k =>
              simp only [List.eraseIdx_cons_succ, CoxeterSystem.wordProd_cons,
                ← Γ.racgSimple_def] at hje
              have hlen_ts : Γ.rightAngledCoxeterSystem.length
                  (Γ.rightAngledCoxeterSystem.wordProd ω * Γ.racgSimple s₀) <
                  Γ.rightAngledCoxeterSystem.length
                    (Γ.rightAngledCoxeterSystem.wordProd ω) := by
                have hc : Γ.rightAngledCoxeterSystem.wordProd ω * Γ.racgSimple s₀ =
                    Γ.rightAngledCoxeterSystem.wordProd (ω.eraseIdx k) :=
                  mul_left_cancel (a := Γ.racgSimple s₀) (by simpa [mul_assoc] using hje)
                rw [hc, hω.eq]
                have hk : k < ω.length := by simpa using hj
                calc Γ.rightAngledCoxeterSystem.length
                      (Γ.rightAngledCoxeterSystem.wordProd (ω.eraseIdx k))
                    ≤ (ω.eraseIdx k).length :=
                      Γ.rightAngledCoxeterSystem.length_wordProd_le _
                  _ < ω.length := by rw [← List.length_eraseIdx_add_one hk]; omega
              have hRd : Γ.rightAngledCoxeterSystem.IsRightDescent
                  (Γ.rightAngledCoxeterSystem.wordProd ω) s₀ := by
                by_contra hnot
                have := Γ.rightAngledCoxeterSystem.not_isRightDescent_iff.mp hnot
                rw [← Γ.racgSimple_def] at this
                omega
              rw [← CoxeterSystem.isLeftDescent_inv_iff, hvt.1.inv] at hRd
              exact absurd hRd hts₀
          · have hlen_st : Γ.rightAngledCoxeterSystem.length
                (Γ.rightAngledCoxeterSystem.simple s₀ * t) =
                Γ.rightAngledCoxeterSystem.length t + 1 :=
              Γ.rightAngledCoxeterSystem.not_isLeftDescent_iff.mp hts₀
            have hlen_t' : Γ.rightAngledCoxeterSystem.length
                (Γ.racgSimple s₀ * t * Γ.racgSimple s₀) =
                Γ.rightAngledCoxeterSystem.length t + 2 := by
              rw [Γ.racgSimple_def, Γ.rightAngledCoxeterSystem.not_isRightDescent_iff.mp
                (by simpa [Γ.racgSimple_def] using hR), hlen_st]
            have hts₀R : ¬ Γ.rightAngledCoxeterSystem.IsRightDescent t s₀ := by
              rwa [← hvt.1.inv, CoxeterSystem.isRightDescent_inv_iff]
            have hlen_ts₀ : Γ.rightAngledCoxeterSystem.length (t * Γ.racgSimple s₀) =
                Γ.rightAngledCoxeterSystem.length t + 1 := by
              rw [Γ.racgSimple_def, Γ.rightAngledCoxeterSystem.not_isRightDescent_iff.mp hts₀R]
            have hlt_t' : Γ.rightAngledCoxeterSystem.IsLeftDescent
                (Γ.racgSimple s₀ * t * Γ.racgSimple s₀) s₀ := by
              rw [Γ.rightAngledCoxeterSystem.isLeftDescent_iff, ← Γ.racgSimple_def, ← mul_assoc,
                ← mul_assoc, Γ.racgSimple_mul_self, one_mul, hlen_t', hlen_ts₀]
            exact absurd (ih _ hulen u (Γ.racgSimple s₀ * t * Γ.racgSimple s₀) rfl ht' s₀ hlt_t')
              hus₀
        have hadj : Γ.Adj s₀ a := Γ.adj_of_commute_of_isLeftDescent hvt.1 hcomm hts₀ hta
        have hteq : Γ.racgSimple s₀ * t * Γ.racgSimple s₀ = t := by
          rw [hcomm, mul_assoc, Γ.racgSimple_mul_self, mul_one]
        rw [hteq] at ht'
        exact hfinish hadj (ih _ hulen u t rfl ht' a hta)

private lemma exists_common_inversions_mul :
    ∀ n : ℕ, ∀ v w : Γ.RightAngledCoxeterGroup, Γ.rightAngledCoxeterSystem.length v = n →
      ∃ m : Γ.RightAngledCoxeterGroup,
        ∀ t : Γ.RightAngledCoxeterGroup, Γ.rightAngledCoxeterSystem.IsLeftInversion m t ↔
          (Γ.rightAngledCoxeterSystem.IsLeftInversion v t ∧
            Γ.rightAngledCoxeterSystem.IsLeftInversion w t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v w hlen
    by_cases hempty : ¬ ∃ t, Γ.rightAngledCoxeterSystem.IsLeftInversion v t ∧
        Γ.rightAngledCoxeterSystem.IsLeftInversion w t
    · refine ⟨1, fun t ↦ ⟨fun hm ↦ ?_, fun hvw ↦ (hempty ⟨t, hvw⟩).elim⟩⟩
      have := hm.2
      simp at this
    · push Not at hempty
      obtain ⟨t, hvt, hwt⟩ := hempty
      have htne : t ≠ 1 := by
        rintro rfl
        have := hvt.2
        simp at this
      obtain ⟨s, hts⟩ := Γ.rightAngledCoxeterSystem.exists_leftDescent_of_ne_one htne
      have hvs : Γ.rightAngledCoxeterSystem.IsLeftDescent v s :=
        Γ.isLeftDescent_of_isLeftInversion n v t hlen hvt s hts
      have hws : Γ.rightAngledCoxeterSystem.IsLeftDescent w s :=
        Γ.isLeftDescent_of_isLeftInversion _ w t rfl hwt s hts
      let v' := Γ.racgSimple s * v
      let w' := Γ.racgSimple s * w
      have hv'len : Γ.rightAngledCoxeterSystem.length v' < n := by
        have h1 := Γ.rightAngledCoxeterSystem.isLeftDescent_iff.mp hvs
        dsimp only [v']; rw [Γ.racgSimple_def]; omega
      obtain ⟨m', hm'⟩ := ih _ hv'len v' w' rfl
      have hv'd : ¬ Γ.rightAngledCoxeterSystem.IsLeftDescent v' s := by
        rw [show v' = Γ.rightAngledCoxeterSystem.simple s * v by rw [← Γ.racgSimple_def]]
        exact Γ.rightAngledCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.mp hvs
      have hw'd : ¬ Γ.rightAngledCoxeterSystem.IsLeftDescent w' s := by
        rw [show w' = Γ.rightAngledCoxeterSystem.simple s * w by rw [← Γ.racgSimple_def]]
        exact Γ.rightAngledCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.mp hws
      have hms : ¬ Γ.rightAngledCoxeterSystem.IsLeftDescent m' s := by
        intro hm's
        have h1 : Γ.rightAngledCoxeterSystem.IsLeftInversion m' (Γ.racgSimple s) := by
          rwa [Γ.racgSimple_def, CoxeterSystem.isLeftInversion_simple_iff_isLeftDescent]
        have h2 := ((hm' (Γ.racgSimple s)).mp h1).1
        rw [Γ.racgSimple_def, CoxeterSystem.isLeftInversion_simple_iff_isLeftDescent] at h2
        exact hv'd h2
      have hm's : ¬ Γ.rightAngledCoxeterSystem.IsLeftInversion m' (Γ.racgSimple s) := by
        rwa [Γ.racgSimple_def, CoxeterSystem.isLeftInversion_simple_iff_isLeftDescent]
      refine ⟨Γ.racgSimple s * m', fun r ↦ ?_⟩
      have hv_eq : v = Γ.racgSimple s * v' := by simp [v', ← mul_assoc]
      have hw_eq : w = Γ.racgSimple s * w' := by simp [w', ← mul_assoc]
      by_cases hrs : r = Γ.racgSimple s
      · subst r
        have h1 : Γ.rightAngledCoxeterSystem.IsLeftInversion (Γ.racgSimple s * m')
            (Γ.racgSimple s) := by
          rw [Γ.isLeftInversion_simple_mul_iff]
          exact Or.inl ⟨rfl, hm's⟩
        have h2 : Γ.rightAngledCoxeterSystem.IsLeftInversion v (Γ.racgSimple s) := by
          rwa [Γ.racgSimple_def, CoxeterSystem.isLeftInversion_simple_iff_isLeftDescent]
        have h3 : Γ.rightAngledCoxeterSystem.IsLeftInversion w (Γ.racgSimple s) := by
          rwa [Γ.racgSimple_def, CoxeterSystem.isLeftInversion_simple_iff_isLeftDescent]
        simp [h1, h2, h3]
      · have h1 := Γ.isLeftInversion_simple_mul_iff s m' r
        have h2 := hv_eq ▸ Γ.isLeftInversion_simple_mul_iff s v' r
        have h3 := hw_eq ▸ Γ.isLeftInversion_simple_mul_iff s w' r
        simp only [hrs, false_and, false_or, ne_eq, not_false_eq_true, true_and] at h1 h2 h3
        rw [h1, h2, h3, hm']

/-- The image of `W(Γ)` under `Γ.racgInversionBool` is a median cube set in
`({t // IsReflection t} → Bool)`. -/
theorem isMedianCubeSet_range_racgInversionBool :
    PaperLib.CubicalComplex.IsMedianCubeSet (Set.range Γ.racgInversionBool) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _ ha hb hc
    rcases ha with ⟨a, rfl⟩
    rcases hb with ⟨b, rfl⟩
    rcases hc with ⟨c, rfl⟩
    obtain ⟨m₀, hm₀⟩ := Γ.exists_common_inversions_mul _ (a⁻¹ * b) (a⁻¹ * c) rfl
    refine ⟨a * m₀, funext fun t ↦ ?_⟩
    change Γ.racgInversionBool (a * m₀) t =
      Bool.median3 (Γ.racgInversionBool a t) (Γ.racgInversionBool b t) (Γ.racgInversionBool c t)
    rw [Γ.racgInversionBool_mul a m₀ t,
      show b = a * (a⁻¹ * b) by group, show c = a * (a⁻¹ * c) by group,
      Γ.racgInversionBool_mul a (a⁻¹ * b) t, Γ.racgInversionBool_mul a (a⁻¹ * c) t]
    simp only [racgInversionBool_apply, hm₀]
    cases h1 : @decide (Γ.rightAngledCoxeterSystem.IsLeftInversion a t.val)
        (Classical.propDecidable _) <;>
      cases h2 : @decide (Γ.rightAngledCoxeterSystem.IsLeftInversion (a⁻¹ * b) (a⁻¹ * t.val * a))
        (Classical.propDecidable _) <;>
      cases h3 : @decide (Γ.rightAngledCoxeterSystem.IsLeftInversion (a⁻¹ * c) (a⁻¹ * t.val * a))
        (Classical.propDecidable _) <;>
      simp [h2, h3]
  · intro _ _ hu hv
    rcases hu with ⟨u, rfl⟩
    rcases hv with ⟨v, rfl⟩
    obtain ⟨ω, hω, hprod⟩ := Γ.rightAngledCoxeterSystem.exists_isReduced (u⁻¹ * v)
    let f : {t : Γ.RightAngledCoxeterGroup // Γ.rightAngledCoxeterSystem.IsReflection t} →
        Γ.RightAngledCoxeterGroup := fun t ↦ u⁻¹ * t.val * u
    have hf : Function.Injective f := fun t₁ t₂ h ↦ Subtype.ext (by
      have := congrArg (fun x ↦ u * x * u⁻¹) h
      simpa [f, mul_assoc] using this)
    refine (Set.Finite.preimage hf.injOn
      ((Γ.rightAngledCoxeterSystem.leftInvSeq ω).toFinset.finite_toSet)).subset ?_
    intro t ht
    change Γ.racgInversionBool u t ≠ Γ.racgInversionBool v t at ht
    rw [show v = u * (u⁻¹ * v) by group, Γ.racgInversionBool_mul] at ht
    have hinv : Γ.rightAngledCoxeterSystem.IsLeftInversion (u⁻¹ * v) (u⁻¹ * t.val * u) := by
      have htrue : Γ.racgInversionBool (u⁻¹ * v)
          ⟨u⁻¹ * t.val * u, Γ.isReflection_conj_inv t.property⟩ = true := by
        cases h1 : Γ.racgInversionBool u t <;>
          cases h2 : Γ.racgInversionBool
              (u⁻¹ * v) ⟨u⁻¹ * t.val * u, Γ.isReflection_conj_inv t.property⟩ <;>
          simp_all
      simpa [racgInversionBool_apply] using htrue
    rw [Set.mem_preimage, Finset.mem_coe, List.mem_toFinset,
      Γ.rightAngledCoxeterSystem.mem_leftInvSeq_iff_isLeftInversion hω, ← hprod]
    exact hinv
  · intro _ _ hu hv huv
    rcases hu with ⟨u, rfl⟩
    rcases hv with ⟨v, rfl⟩
    have huv' : u⁻¹ * v ≠ 1 := fun h ↦ huv (congrArg Γ.racgInversionBool (inv_mul_eq_one.mp h))
    obtain ⟨s, hs⟩ := Γ.rightAngledCoxeterSystem.exists_leftDescent_of_ne_one huv'
    let t : {t : Γ.RightAngledCoxeterGroup // Γ.rightAngledCoxeterSystem.IsReflection t} :=
      ⟨u * Γ.racgSimple s * u⁻¹, by
        rw [Γ.racgSimple_def]
        exact (Γ.rightAngledCoxeterSystem.isReflection_simple s).conj u⟩
    have hconj : u⁻¹ * t.val * u = Γ.racgSimple s := by simp [t, mul_assoc]
    refine ⟨t, ?_, ⟨u * Γ.racgSimple s, funext fun r ↦ ?_⟩⟩
    · rw [show v = u * (u⁻¹ * v) by group, Γ.racgInversionBool_mul]
      have htrue : Γ.racgInversionBool (u⁻¹ * v)
          ⟨u⁻¹ * t.val * u, Γ.isReflection_conj_inv t.property⟩ = true := by
        rw [racgInversionBool_apply, decide_eq_true_eq]
        dsimp only
        rw [hconj, Γ.racgSimple_def, CoxeterSystem.isLeftInversion_simple_iff_isLeftDescent]
        exact hs
      cases h1 : Γ.racgInversionBool u t <;> simp [htrue]
    · rw [Γ.racgInversionBool_mul u (Γ.racgSimple s) r]
      by_cases hrt : r = t
      · subst r
        have htrue : Γ.racgInversionBool (Γ.racgSimple s)
            ⟨u⁻¹ * t.val * u, Γ.isReflection_conj_inv t.property⟩ = true := by
          simp [racgInversionBool_apply, hconj, Γ.racgSimple_def,
            CoxeterSystem.isLeftInversion_simple_iff_isLeftDescent,
            Γ.rightAngledCoxeterSystem.isLeftDescent_iff]
        rw [htrue, PaperLib.CubicalComplex.flipCoord_self]
        cases h1 : Γ.racgInversionBool u t <;> simp
      · have hne : u⁻¹ * r.val * u ≠ Γ.racgSimple s := fun heq ↦ hrt (Subtype.ext (by
          have := congrArg (fun x ↦ u * x * u⁻¹) heq
          simpa [t, mul_assoc] using this))
        have hfalse : Γ.racgInversionBool (Γ.racgSimple s)
            ⟨u⁻¹ * r.val * u, Γ.isReflection_conj_inv r.property⟩ = false := by
          simp only [racgInversionBool_apply, decide_eq_false_iff_not]
          intro hinv
          have hlen := hinv.2
          rw [Γ.racgSimple_def, CoxeterSystem.length_simple] at hlen
          have h0 : Γ.rightAngledCoxeterSystem.length ((u⁻¹ * r.val * u) * Γ.racgSimple s) = 0 := by
            rw [Γ.racgSimple_def]
            omega
          rw [CoxeterSystem.length_eq_zero_iff] at h0
          exact hne ((mul_eq_one_iff_eq_inv.mp h0).trans (Γ.racgSimple_inv s))
        rw [hfalse, Bool.xor_false, PaperLib.CubicalComplex.flipCoord_ne _ hrt]

end InversionMedian

end SimpleGraph
