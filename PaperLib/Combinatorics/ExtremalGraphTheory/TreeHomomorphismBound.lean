module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.HomomorphismPartition
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Analysis.MeanInequalities
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Sidorenko's Tree Homomorphism Inequality

This module proves Sidorenko's tree homomorphism bound under standard Lean axioms: for every finite
tree `T : SimpleGraph U`, every center vertex `r : U`, and every finite symmetric digraph
`H : Digraph W` (possibly containing self-loops), the number of relational homomorphisms from `T`
into `H` is bounded above by the number of relational homomorphisms from `starGraph r` into `H`:
`Nat.card {f : U → W // IsRelHom T H.Adj f} ≤`
`Nat.card {f : U → W // IsRelHom (starGraph r) H.Adj f}`.

Following the degree-weighted leaf-peeling identity of Levin–Peres and Lüchtrath–Mönch, we evaluate
the star homomorphism count `∑ w : W, H.outDegree w ^ (Fintype.card U - 1)`, prove by induction on
`Fintype.card U` that for every root `v : U` and weight `g : W → ℝ` the degree-weighted sum over
homomorphisms equals `∑ w : W, (H.outDegree w : ℝ) * g w`, and combine this identity with the
weighted arithmetic-geometric mean inequality. We then deduce the loopless `SimpleGraph.Hom`
specialization, the Hoffman–London path-to-star inequality for `pathGraph n`, and a four-vertex
matching counterexample showing that connectivity of `T` cannot be weakened to acyclicity alone.

## Main declarations

* `SimpleGraph.card_isRelHom_starGraph`: exact formula
  `Nat.card {f : U → W // IsRelHom (starGraph r) H.Adj f} = ∑ w : W, H.outDegree w ^ (|U| - 1)`
  for any finite symmetric digraph `H`.
* `SimpleGraph.IsTree.sum_degree_zpow_mul_isRelHom`: degree-weighted leaf-peeling identity
  equating `∑ f, (∏ u, (H.outDegree (f u)) ^ (1 - deg_T(u))) * g (f v)` to
  `∑ w, H.outDegree w * g w` for every finite tree `T` and finite symmetric digraph `H`.
* `SimpleGraph.IsTree.card_isRelHom_le_starGraph`: Sidorenko's tree homomorphism inequality for
  relational homomorphisms into finite symmetric digraphs (allowing self-loops).
* `SimpleGraph.IsTree.card_hom_le_starGraph`: loopless `SimpleGraph.Hom` specialization
  `Nat.card (T →g H) ≤ Nat.card (starGraph r →g H)`.
* `SimpleGraph.card_isRelHom_pathGraph_le_starGraph`: Hoffman–London path-to-star homomorphism
  bound for `pathGraph n` (`r : Fin n`).
* `SimpleGraph.exists_forest_card_hom_gt_starGraph`: disconnected acyclic forest on `Fin 4`
  strictly exceeding the star homomorphism count into `⊤ : SimpleGraph (Fin 2)`.

## References

* David Galvin, Emily McMillon, JD Nir, Amanda Redlich, *Long paths need not minimize
  $H$-colorings among trees*, arXiv:2510.18770 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace SimpleGraph

open PaperLib.SimpleGraph

section General

variable {U W : Type*}

private lemma natCard_subtype_ne {α : Type*} [Fintype α] (a : α) :
    Nat.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h : Finset.univ.filter (fun x : α ↦ x ≠ a) = Finset.univ.erase a := by
    ext x; simp [and_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

private def starFiberEquiv [DecidableEq U] (r : U) {H : Digraph W} (hH : H.IsSymmetric) (w : W) :
    {f : {f : U → W // IsRelHom (starGraph r) H.Adj f} // f.val r = w} ≃
      ({u : U // u ≠ r} → {z : W // H.Adj w z}) where
  toFun f u := ⟨f.val.val u.val, by
    have hadj : H.Adj (f.val.val r) (f.val.val u.val) :=
        f.val.property (starGraph_center_adj u.property.symm)
    rwa [f.property] at hadj⟩
  invFun g :=
    ⟨⟨fun u ↦ if hu : u = r then w else (g ⟨u, hu⟩).val, fun x y hxy ↦ by
        obtain ⟨hne, rfl | rfl⟩ := starGraph_adj.mp hxy
        · have hy : y ≠ x := hne.symm
          simp only [↓reduceDIte, hy]; exact (g ⟨y, hy⟩).property
        · simp only [hne, ↓reduceDIte]; exact hH (g ⟨x, hne⟩).property⟩, by simp⟩
  left_inv f := by
    ext u; by_cases hu : u = r
    · subst hu; simpa using f.property.symm
    · simp [hu]
  right_inv g := by ext u; simp [u.property]

private lemma natCard_adj_subtype_eq_outDegree [Fintype W] (H : Digraph W) (w : W) :
    Nat.card {z : W // H.Adj w z} = H.outDegree w := by
  rw [H.outDegree_eq_ncard, H.outNeighborSet_def, ← Nat.card_coe_set_eq]
  rfl

/-- For any finite vertex type `U` with center `r : U` and any finite symmetric digraph
`H : Digraph W` (allowing self-loops), the number of relational homomorphisms from `starGraph r`
into `H.Adj` equals `∑ w : W, H.outDegree w ^ (Fintype.card U - 1)`. -/
theorem card_isRelHom_starGraph [Fintype U] [Fintype W] (r : U)
    {H : Digraph W} (hH : H.IsSymmetric) :
    Nat.card {f : U → W // IsRelHom (starGraph r) H.Adj f} =
      ∑ w : W, H.outDegree w ^ (Fintype.card U - 1) := by
  classical
  rw [Nat.card_eq_fintype_card,
    Fintype.card_congr
      (Equiv.sigmaFiberEquiv fun f : {f : U → W // IsRelHom (starGraph r) H.Adj f} ↦ f.val r).symm,
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fintype.card_congr (starFiberEquiv r hH w), Fintype.card_fun,
    ← Nat.card_eq_fintype_card (α := {z : W // H.Adj w z}),
    natCard_adj_subtype_eq_outDegree H w,
    ← Nat.card_eq_fintype_card (α := {u : U // u ≠ r}), natCard_subtype_ne r]

private def relHomEquivOfSubsingleton [Subsingleton U] (G : SimpleGraph U) (R : W → W → Prop)
    (v : U) : {f : U → W // IsRelHom G R f} ≃ W where
  toFun f := f.val v
  invFun w := ⟨fun _ ↦ w, fun x y hxy ↦ False.elim (G.ne_of_adj hxy (Subsingleton.elim x y))⟩
  left_inv f := Subtype.ext <| funext fun u ↦ congrArg f.val (Subsingleton.elim v u)
  right_inv _ := rfl

private lemma natCard_neighborSet_eq_degree [Fintype U] (G : SimpleGraph U)
    [DecidableRel G.Adj] (u : U) :
    Nat.card (G.neighborSet u) = G.degree u := by
  rw [Nat.card_eq_fintype_card, ← G.card_neighborFinset_eq_degree, G.neighborFinset_def,
    Set.toFinset_card]

private lemma exists_leaf_ne_of_isTree [Fintype U] [Nontrivial U] {T : SimpleGraph U}
    [DecidableRel T.Adj] (hT : T.IsTree) (v : U) :
    ∃ ℓ : U, ℓ ≠ v ∧ T.degree ℓ = 1 := by
  obtain ⟨u₁, u₂, hne, hd₁, hd₂⟩ := hT.exists_ne_and_degree_eq_one
  by_cases hu₁ : u₁ = v
  · exact ⟨u₂, hu₁ ▸ hne.symm, hd₂⟩
  · exact ⟨u₁, hu₁, hd₁⟩

private def leafRes {T : SimpleGraph U} {H : Digraph W} (ℓ : U)
    (f : {f : U → W // IsRelHom T H.Adj f}) :
    {f' : ({ℓ}ᶜ : Set U) → W // IsRelHom (T.induce {ℓ}ᶜ) H.Adj f'} :=
  ⟨fun u' ↦ f.val u'.val, fun _ _ h ↦ f.property h⟩

private def leafFiberEquiv [DecidableEq U] {T : SimpleGraph U} {H : Digraph W}
    (hH : H.IsSymmetric) {ℓ p : U} (hℓp : T.Adj ℓ p) (hp_uniq : ∀ y, T.Adj ℓ y → y = p)
    (f' : {f' : ({ℓ}ᶜ : Set U) → W // IsRelHom (T.induce {ℓ}ᶜ) H.Adj f'}) :
    {f : {f : U → W // IsRelHom T H.Adj f} // leafRes ℓ f = f'} ≃
      {y : W // H.Adj (f'.val ⟨p, (T.ne_of_adj hℓp).symm⟩) y} where
  toFun f := ⟨f.val.val ℓ, by
    have hp : f.val.val p = f'.val ⟨p, (T.ne_of_adj hℓp).symm⟩ :=
      congrFun (congrArg Subtype.val f.property) ⟨p, (T.ne_of_adj hℓp).symm⟩
    rw [← hp]; exact f.val.property hℓp.symm⟩
  invFun y :=
    ⟨⟨fun u ↦ if hu : u = ℓ then y.val else f'.val ⟨u, hu⟩, fun a b hab ↦ by
        have hab_ne : a ≠ b := T.ne_of_adj hab
        by_cases ha : a = ℓ
        · subst ha; have hb : b ≠ a := hab_ne.symm
          have hbp := hp_uniq b hab; subst hbp
          simp only [↓reduceDIte, hb]; exact hH y.property
        · by_cases hb : b = ℓ
          · subst hb; have hap := hp_uniq a hab.symm; subst hap
            simp only [ha, ↓reduceDIte]; exact y.property
          · simp only [ha, hb, ↓reduceDIte]; exact f'.property hab⟩, by
        ext u'; have hu' : u'.val ≠ ℓ := u'.property; simp [leafRes, hu']⟩
  left_inv f := by
    ext u; by_cases hu : u = ℓ
    · subst hu; simp
    · have hfu : f'.val ⟨u, hu⟩ = f.val.val u :=
        (congrFun (congrArg Subtype.val f.property) ⟨u, hu⟩).symm
      simpa [hu] using hfu
  right_inv _ := by ext; simp

private lemma natCard_induce_neighborSet_of_ne {T : SimpleGraph U}
    {ℓ p : U} (hp_uniq : ∀ y, T.Adj ℓ y → y = p)
    (u' : ({ℓ}ᶜ : Set U)) (hu' : u'.val ≠ p) :
    Nat.card ((T.induce {ℓ}ᶜ).neighborSet u') = Nat.card (T.neighborSet u'.val) :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      invFun := fun x ↦ ⟨⟨x.val, fun hxℓ ↦ by
        rw [Set.mem_singleton_iff] at hxℓ
        have hadj : T.Adj x.val u'.val := x.property.symm
        rw [hxℓ] at hadj; exact hu' (hp_uniq u'.val hadj)⟩, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma natCard_induce_neighborSet_parent [Finite U] {T : SimpleGraph U}
    {ℓ p : U} (hℓp : T.Adj ℓ p) :
    Nat.card (T.neighborSet p) =
      Nat.card ((T.induce {ℓ}ᶜ).neighborSet ⟨p, (T.ne_of_adj hℓp).symm⟩) + 1 := by
  have := Fintype.ofFinite U
  classical
  let p' : ({ℓ}ᶜ : Set U) := ⟨p, (T.ne_of_adj hℓp).symm⟩
  let ℓ_nb : T.neighborSet p := ⟨ℓ, hℓp.symm⟩
  have heq : Nat.card ((T.induce {ℓ}ᶜ).neighborSet p') =
      Nat.card {x : T.neighborSet p // x ≠ ℓ_nb} :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨⟨x.val.val, x.property⟩, fun h ↦ x.val.property (congrArg Subtype.val h)⟩
        invFun := fun x ↦ ⟨⟨x.val.val, fun h ↦ x.property (Subtype.ext h)⟩, x.val.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [heq, natCard_subtype_ne ℓ_nb, Nat.card_eq_fintype_card]
  have : 0 < Fintype.card (T.neighborSet p) := Fintype.card_pos_iff.mpr ⟨ℓ_nb⟩
  omega

private lemma outDegree_mul_zpow_parent [Fintype W]
    {G : SimpleGraph U} {H : Digraph W}
    (f : {f : U → W // IsRelHom G H.Adj f}) (u : U) :
    (H.outDegree (f.val u) : ℝ) *
        (H.outDegree (f.val u) : ℝ) ^ (1 - ((Nat.card (G.neighborSet u) + 1 : ℕ) : ℤ)) =
      (H.outDegree (f.val u) : ℝ) ^ (1 - (Nat.card (G.neighborSet u) : ℤ)) := by
  set d : ℝ := (H.outDegree (f.val u) : ℝ)
  set k : ℕ := Nat.card (G.neighborSet u)
  by_cases hd : H.outDegree (f.val u) = 0
  · have hd0 : d = 0 := by simp [d, hd]
    have hempty : IsEmpty (G.neighborSet u) :=
      ⟨fun ⟨q, hq⟩ ↦ H.outDegree_eq_zero_iff.mp hd (f.val q) (f.property hq)⟩
    have hk : k = 0 := by simp [k]
    simp [hd0, hk]
  · have hd0 : d ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hexp : (1 : ℤ) - ((k + 1 : ℕ) : ℤ) = (1 - (k : ℤ)) - 1 := by omega
    rw [hexp, zpow_sub_one₀ hd0, mul_comm, inv_mul_cancel_right₀ hd0]

private lemma leaf_peel_sum_eq [Fintype U] [Fintype W] {T : SimpleGraph U}
    {H : Digraph W} (hH : H.IsSymmetric) (g : W → ℝ) {ℓ p v : U}
    (hℓv : ℓ ≠ v) (hdegℓ : Nat.card (T.neighborSet ℓ) = 1)
    (hℓp : T.Adj ℓ p) (hp_uniq : ∀ y, T.Adj ℓ y → y = p)
    [Fintype ({ℓ}ᶜ : Set U)]
    [instF : Fintype {f : U → W // IsRelHom T H.Adj f}]
    [instF' : Fintype {f' : ({ℓ}ᶜ : Set U) → W // IsRelHom (T.induce {ℓ}ᶜ) H.Adj f'}] :
    ∑ f : {f : U → W // IsRelHom T H.Adj f},
        (∏ u : U, (H.outDegree (f.val u) : ℝ) ^ (1 - (Nat.card (T.neighborSet u) : ℤ))) *
          g (f.val v) =
      ∑ f' : {f' : ({ℓ}ᶜ : Set U) → W // IsRelHom (T.induce {ℓ}ᶜ) H.Adj f'},
        (∏ u' : ({ℓ}ᶜ : Set U),
            (H.outDegree (f'.val u') : ℝ) ^
              (1 - (Nat.card ((T.induce {ℓ}ᶜ).neighborSet u') : ℤ))) *
          g (f'.val ⟨v, hℓv.symm⟩) := by
  classical
  let S : Set U := {ℓ}ᶜ
  let T' : SimpleGraph S := T.induce S
  let v' : S := ⟨v, hℓv.symm⟩
  let p' : S := ⟨p, (T.ne_of_adj hℓp).symm⟩
  have hLHS :
      (∑ f ∈ @Finset.univ _ instF,
          (∏ u : U, (H.outDegree (f.val u) : ℝ) ^ (1 - (Nat.card (T.neighborSet u) : ℤ))) *
            g (f.val v)) =
        ∑ f : {f : U → W // IsRelHom T H.Adj f},
          (∏ u : U, (H.outDegree (f.val u) : ℝ) ^ (1 - (Nat.card (T.neighborSet u) : ℤ))) *
            g (f.val v) := by congr 1
  have hRHS :
      (∑ f' ∈ @Finset.univ _ instF',
          (∏ u' : S, (H.outDegree (f'.val u') : ℝ) ^ (1 - (Nat.card (T'.neighborSet u') : ℤ))) *
            g (f'.val v')) =
        ∑ f' : {f' : S → W // IsRelHom T' H.Adj f'},
          (∏ u' : S, (H.outDegree (f'.val u') : ℝ) ^ (1 - (Nat.card (T'.neighborSet u') : ℤ))) *
            g (f'.val v') := by congr 1
  rw [hLHS, hRHS, ← (Equiv.sigmaFiberEquiv (leafRes (H := H) ℓ)).sum_comp, Fintype.sum_sigma]
  simp only [Equiv.sigmaFiberEquiv_apply]
  refine Finset.sum_congr rfl fun f' _ ↦ ?_
  have hconst :
      ∀ f : {f : {f : U → W // IsRelHom T H.Adj f} // leafRes ℓ f = f'},
        (∏ u : U, (H.outDegree (f.val.val u) : ℝ) ^ (1 - (Nat.card (T.neighborSet u) : ℤ))) *
            g (f.val.val v) =
          (∏ u' : S,
              (H.outDegree (f'.val u') : ℝ) ^ (1 - (Nat.card (T.neighborSet u'.val) : ℤ))) *
            g (f'.val v') := by
    intro f
    have hf_on_S : ∀ u' : S, f.val.val u'.val = f'.val u' :=
      fun u' ↦ congrFun (congrArg Subtype.val f.property) u'
    rw [hf_on_S v', ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ), hdegℓ]
    simp only [Nat.cast_one, sub_self, zpow_zero, one_mul]
    congr 1
    have hemb : (Finset.univ.erase ℓ) =
        (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext u; simp [S]
    rw [hemb, Finset.prod_map]
    exact Finset.prod_congr rfl fun u' _ ↦ by simp [hf_on_S u']
  rw [Finset.sum_congr rfl fun f _ ↦ hconst f, Finset.sum_const, Finset.card_univ,
    Fintype.card_congr (leafFiberEquiv hH hℓp hp_uniq f'),
    ← Nat.card_eq_fintype_card (α := {y : W // H.Adj (f'.val p') y}),
    natCard_adj_subtype_eq_outDegree H (f'.val p'), nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p'), ← mul_assoc,
    natCard_induce_neighborSet_parent hℓp, outDegree_mul_zpow_parent f' p',
    ← Finset.mul_prod_erase Finset.univ
      (fun u' : S ↦ (H.outDegree (f'.val u') : ℝ) ^ (1 - (Nat.card (T'.neighborSet u') : ℤ)))
      (Finset.mem_univ p')]
  congr 1
  refine Finset.prod_congr rfl fun u' hu' ↦ ?_
  rw [natCard_induce_neighborSet_of_ne hp_uniq u'
    (fun h ↦ (Finset.ne_of_mem_erase hu') (Subtype.ext h))]

private lemma sum_degree_zpow_mul_isRelHom_aux.{u, v} {W : Type v} [Fintype W]
    {H : Digraph W} (hH : H.IsSymmetric) (g : W → ℝ) (n : ℕ) :
    ∀ {U : Type u} [Fintype U] {T : SimpleGraph U}
      [Fintype {f : U → W // IsRelHom T H.Adj f}],
      T.IsTree → Fintype.card U = n → ∀ (v : U),
      ∑ f : {f : U → W // IsRelHom T H.Adj f},
          (∏ u : U, (H.outDegree (f.val u) : ℝ) ^ (1 - (Nat.card (T.neighborSet u) : ℤ))) *
            g (f.val v) =
        ∑ w : W, (H.outDegree w : ℝ) * g w := by
  induction n with
  | zero =>
    intro U _ T _ hT hn _
    have : Nonempty U := hT.connected.nonempty
    exact False.elim (Nat.ne_of_gt Fintype.card_pos hn)
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · intro U _ T _ _ hn v
      classical
      have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have hnb : Nat.card (T.neighborSet v) = 0 :=
        Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨x, hx⟩ ↦ T.ne_of_adj hx (Subsingleton.elim v x)⟩)
      have huniv : (Finset.univ : Finset U) = {v} := by ext u; simp [Subsingleton.elim u v]
      rw [← (relHomEquivOfSubsingleton T H.Adj v).symm.sum_comp]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.prod_congr huniv (fun _ _ ↦ rfl), Finset.prod_singleton, hnb]
      simp [relHomEquivOfSubsingleton]
    · intro U _ T _ hT hn v
      classical
      have hnt : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨ℓ, hℓv, hdegℓ⟩ := exists_leaf_ne_of_isTree hT v
      obtain ⟨p, hℓp, hp_uniq⟩ := T.degree_eq_one_iff_existsUnique_adj.mp hdegℓ
      have hT' : (T.induce ({ℓ}ᶜ : Set U)).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdegℓ, hT.isAcyclic.induce {ℓ}ᶜ⟩
      have hcardS : Fintype.card ({ℓ}ᶜ : Set U) = m := by
        have hS : Fintype.card ({ℓ}ᶜ : Set U) = Nat.card {u : U // u ≠ ℓ} :=
          (Nat.card_eq_fintype_card (α := {u : U // u ≠ ℓ})).symm
        rw [hS, natCard_subtype_ne ℓ, hn]; omega
      have hdegℓ_card : Nat.card (T.neighborSet ℓ) = 1 := by
        rw [natCard_neighborSet_eq_degree, hdegℓ]
      rw [leaf_peel_sum_eq hH g hℓv hdegℓ_card hℓp hp_uniq]
      exact ih hT' hcardS ⟨v, hℓv.symm⟩

/-- **Degree-weighted tree homomorphism identity** (Levin–Peres; Lüchtrath–Mönch): for any finite
tree `T : SimpleGraph U`, any root vertex `v : U`, any finite symmetric digraph `H : Digraph W`
(allowing self-loops), and any weight `g : W → ℝ`, summing
`(∏ u : U, (H.outDegree (f u) : ℝ) ^ (1 - deg_T(u))) * g (f v)` over all relational homomorphisms
`f` from `T` into `H.Adj` yields `∑ w : W, (H.outDegree w : ℝ) * g w`. -/
theorem IsTree.sum_degree_zpow_mul_isRelHom [Fintype U] [Fintype W]
    {T : SimpleGraph U} (hT : T.IsTree) (v : U)
    {H : Digraph W} (hH : H.IsSymmetric)
    [Fintype {f : U → W // IsRelHom T H.Adj f}] (g : W → ℝ) :
    ∑ f : {f : U → W // IsRelHom T H.Adj f},
        (∏ u : U, (H.outDegree (f.val u) : ℝ) ^ (1 - (Nat.card (T.neighborSet u) : ℤ))) *
          g (f.val v) =
      ∑ w : W, (H.outDegree w : ℝ) * g w :=
  sum_degree_zpow_mul_isRelHom_aux hH g (Fintype.card U) hT rfl v

private lemma sum_degree_sub_one_eq_card_sub_two [Fintype U] {T : SimpleGraph U}
    [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card U) :
    ∑ u : U, (T.degree u - 1) = Fintype.card U - 2 := by
  have hnt : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos : ∀ u : U, 1 ≤ T.degree u :=
    fun u ↦ hT.minDegree_eq_one_of_nontrivial ▸ T.minDegree_le_degree u
  have hcard : (∑ _ : U, (1 : ℕ)) = Fintype.card U := by simp
  have hadd : (∑ u : U, (T.degree u - 1)) + Fintype.card U = ∑ u : U, T.degree u := by
    rw [← hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by have := hpos u; omega
  have hedges : T.edgeFinset.card + 1 = Fintype.card U := hT.card_edgeFinset
  have hdegsum : ∑ u : U, T.degree u = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
  omega

/-- **Sidorenko's tree homomorphism inequality**: for any finite tree `T : SimpleGraph U`, any
center vertex `r : U`, and any finite symmetric digraph `H : Digraph W` (allowing self-loops),
there are at most as many relational homomorphisms from `T` into `H` as from `starGraph r` into
`H`. -/
theorem IsTree.card_isRelHom_le_starGraph [Finite U] [Finite W]
    {T : SimpleGraph U} (hT : T.IsTree) (r : U)
    {H : Digraph W} (hH : H.IsSymmetric) :
    Nat.card {f : U → W // IsRelHom T H.Adj f} ≤
      Nat.card {f : U → W // IsRelHom (starGraph r) H.Adj f} := by
  have := Fintype.ofFinite U
  have := Fintype.ofFinite W
  classical
  have hcard_pos : 1 ≤ Fintype.card U := by
    have : Nonempty U := hT.connected.nonempty
    exact Fintype.card_pos
  rcases lt_trichotomy (Fintype.card U) 2 with hn1 | hn2 | hn3
  · have hn_eq : Fintype.card U = 1 := by omega
    have hsub : Subsingleton U := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [Nat.card_eq_fintype_card, Fintype.card_congr (relHomEquivOfSubsingleton T H.Adj r),
      card_isRelHom_starGraph r hH, hn_eq]; simp
  · have hnt : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hdeg1 : ∀ u : U, Nat.card (T.neighborSet u) = 1 := fun u ↦ by
      rw [natCard_neighborSet_eq_degree]
      have hlo : 1 ≤ T.degree u := hT.minDegree_eq_one_of_nontrivial ▸ T.minDegree_le_degree u
      have hhi : T.degree u < Fintype.card U := T.degree_lt_card_verts u
      omega
    have hid := hT.sum_degree_zpow_mul_isRelHom r hH (fun _ ↦ (1 : ℝ))
    simp only [hdeg1, Nat.cast_one, sub_self, zpow_zero, Finset.prod_const_one, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at hid
    have hstar : (Nat.card {f : U → W // IsRelHom (starGraph r) H.Adj f} : ℝ) =
        ∑ w : W, (H.outDegree w : ℝ) := by
      rw [card_isRelHom_starGraph r hH, hn2]; simp
    exact Nat.cast_le (α := ℝ).mp (hid.trans hstar.symm).le
  · set n : ℕ := Fintype.card U
    have hnt : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
    have hn2_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := hn2_pos.ne'
    have hdeg_ge : ∀ u : U, 1 ≤ T.degree u :=
      fun u ↦ hT.minDegree_eq_one_of_nontrivial ▸ T.minDegree_le_degree u
    let p : U → ℝ := fun u ↦ ((T.degree u - 1 : ℕ) : ℝ) / ((n - 2 : ℕ) : ℝ)
    have hp_nonneg : ∀ u ∈ (Finset.univ : Finset U), 0 ≤ p u :=
      fun u _ ↦ div_nonneg (Nat.cast_nonneg _) hn2_pos.le
    have hp_sum : ∑ u : U, p u = 1 := by
      simp only [p, ← Finset.sum_div, ← Nat.cast_sum,
        sum_degree_sub_one_eq_card_sub_two hT (by omega)]
      exact div_self hn2_ne
    let wT : {f : U → W // IsRelHom T H.Adj f} → ℝ :=
      fun f ↦ ∏ u : U, (H.outDegree (f.val u) : ℝ) ^ (1 - (Nat.card (T.neighborSet u) : ℤ))
    have hpointwise : ∀ f : {f : U → W // IsRelHom T H.Adj f},
        (1 : ℝ) ≤ ∑ u : U, p u * (wT f * (H.outDegree (f.val u) : ℝ) ^ (n - 2)) := by
      intro f
      have hd_pos : ∀ u : U, 0 < (H.outDegree (f.val u) : ℝ) := fun u ↦ by
        have hpos_deg : 0 < T.degree u := by have := hdeg_ge u; omega
        obtain ⟨u', hu'⟩ := (T.degree_pos_iff_exists_adj u).mp hpos_deg
        exact Nat.cast_pos.mpr (H.outDegree_pos_iff.mpr ⟨f.val u', f.property hu'⟩)
      let z : U → ℝ := fun u ↦ (H.outDegree (f.val u) : ℝ) ^ (n - 2)
      have hz_nonneg : ∀ u ∈ (Finset.univ : Finset U), 0 ≤ z u :=
        fun u _ ↦ pow_nonneg (hd_pos u).le _
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ p z hp_nonneg hp_sum hz_nonneg
      have hgeom :
          ∏ u : U, z u ^ p u = ∏ u : U, (H.outDegree (f.val u) : ℝ) ^ (T.degree u - 1) := by
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        rw [show z u = (H.outDegree (f.val u) : ℝ) ^ (((n - 2 : ℕ) : ℝ)) from
          (Real.rpow_natCast _ _).symm, ← Real.rpow_mul (hd_pos u).le,
          mul_div_cancel₀ _ hn2_ne, Real.rpow_natCast]
      have hcancel : wT f * ∏ u : U, (H.outDegree (f.val u) : ℝ) ^ (T.degree u - 1) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun u _ ↦ ?_
        have hdu : 1 ≤ T.degree u := hdeg_ge u
        rw [natCard_neighborSet_eq_degree, ← zpow_natCast, ← zpow_add₀ (hd_pos u).ne']
        have hexp : (1 : ℤ) - (T.degree u : ℤ) + ((T.degree u - 1 : ℕ) : ℤ) = 0 := by omega
        rw [hexp, zpow_zero]
      have hwT_nn : 0 ≤ wT f := Finset.prod_nonneg fun u _ ↦ zpow_nonneg (hd_pos u).le _
      calc
        (1 : ℝ) = wT f * ∏ u : U, z u ^ p u := by rw [hgeom, hcancel]
        _ ≤ wT f * ∑ u : U, p u * z u := mul_le_mul_of_nonneg_left hamgm hwT_nn
        _ = ∑ u : U, p u * (wT f * z u) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) ↦ hpointwise f
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card] at hsum
    rw [Finset.sum_comm] at hsum
    have hrhs : (∑ u : U, ∑ f : {f : U → W // IsRelHom T H.Adj f},
        p u * (wT f * (H.outDegree (f.val u) : ℝ) ^ (n - 2))) =
          (Nat.card {f : U → W // IsRelHom (starGraph r) H.Adj f} : ℝ) := by
      have hinner : ∀ u : U,
          (∑ f : {f : U → W // IsRelHom T H.Adj f},
              p u * (wT f * (H.outDegree (f.val u) : ℝ) ^ (n - 2))) =
            p u * ∑ w : W, (H.outDegree w : ℝ) ^ (n - 1) := fun u ↦ by
        rw [← Finset.mul_sum]; congr 1
        rw [hT.sum_degree_zpow_mul_isRelHom u hH (fun w ↦ (H.outDegree w : ℝ) ^ (n - 2))]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [(show n - 1 = (n - 2) + 1 by omega), pow_succ']
      rw [Finset.sum_congr rfl fun u _ ↦ hinner u, ← Finset.sum_mul, hp_sum, one_mul,
        card_isRelHom_starGraph r hH]
      push_cast; rfl
    exact Nat.cast_le (α := ℝ).mp (hsum.trans_eq hrhs)

private lemma natCard_hom_eq_card_isRelHom_toDigraph (G : SimpleGraph U) (H : SimpleGraph W) :
    Nat.card (G →g H) = Nat.card {f : U → W // IsRelHom G H.toDigraph.Adj f} := by
  refine Nat.card_congr ((homEquivIsRelHom G H).trans (Equiv.subtypeEquivRight fun f ↦ ?_))
  simp only [isRelHom_iff, toDigraph_adj]

/-- Loopless `SimpleGraph.Hom` specialization of Sidorenko's tree homomorphism inequality: for any
finite tree `T : SimpleGraph U`, any center vertex `r : U`, and any finite simple graph
`H : SimpleGraph W`, `Nat.card (T →g H) ≤ Nat.card (starGraph r →g H)`. -/
theorem IsTree.card_hom_le_starGraph [Finite U] [Finite W]
    {T : SimpleGraph U} (hT : T.IsTree) (r : U) (H : SimpleGraph W) :
    Nat.card (T →g H) ≤ Nat.card (starGraph r →g H) := by
  rw [natCard_hom_eq_card_isRelHom_toDigraph T H,
    natCard_hom_eq_card_isRelHom_toDigraph (starGraph r) H]
  exact hT.card_isRelHom_le_starGraph r H.isSymmetric_toDigraph

/-- **Hoffman–London path-to-star homomorphism inequality**: for every `r : Fin n` (`1 ≤ n`) and
every finite symmetric digraph `H : Digraph W` (allowing self-loops), the path graph `pathGraph n`
admits at most as many relational homomorphisms into `H` as `starGraph r`. -/
theorem card_isRelHom_pathGraph_le_starGraph [Finite W] {n : ℕ} (r : Fin n)
    {H : Digraph W} (hH : H.IsSymmetric) :
    Nat.card {f : Fin n → W // IsRelHom (pathGraph n) H.Adj f} ≤
      Nat.card {f : Fin n → W // IsRelHom (starGraph r) H.Adj f} :=
  (isTree_pathGraph.mpr r.pos.ne').card_isRelHom_le_starGraph r hH

end General

section Sharpness

private def twoEdgeForest : SimpleGraph (Fin 4) :=
  edge (0 : Fin 4) 1 ⊔ edge 2 3

private lemma isAcyclic_twoEdgeForest : twoEdgeForest.IsAcyclic := by
  have h1 : (edge (0 : Fin 4) 1).IsAcyclic := by
    have hbot : ¬ (⊥ : SimpleGraph (Fin 4)).Reachable 0 1 := by simp
    simpa using isAcyclic_bot.sup_edge_of_not_reachable hbot
  have hnr : ¬ (edge (0 : Fin 4) 1).Reachable 2 3 := by
    rintro ⟨p⟩
    cases p with
    | @cons _ x _ hadj _ => fin_cases x <;> simp [edge_adj] at hadj
  exact h1.sup_edge_of_not_reachable hnr

/-- Connectivity in `SimpleGraph.IsTree.card_hom_le_starGraph` cannot be weakened to acyclicity
alone: the two-edge matching forest on `Fin 4` is acyclic yet admits strictly more homomorphisms
into `⊤ : SimpleGraph (Fin 2)` (`4`) than `starGraph (0 : Fin 4)` (`2`). -/
theorem exists_forest_card_hom_gt_starGraph :
    ∃ G : SimpleGraph (Fin 4), G.IsAcyclic ∧
      Nat.card (starGraph (0 : Fin 4) →g (⊤ : SimpleGraph (Fin 2))) <
        Nat.card (G →g (⊤ : SimpleGraph (Fin 2))) := by
  refine ⟨twoEdgeForest, isAcyclic_twoEdgeForest, ?_⟩
  have hstar : Nat.card (starGraph (0 : Fin 4) →g (⊤ : SimpleGraph (Fin 2))) = 2 := by
    rw [natCard_hom_eq_card_isRelHom_toDigraph,
      card_isRelHom_starGraph (0 : Fin 4) (⊤ : SimpleGraph (Fin 2)).isSymmetric_toDigraph]
    have hdeg : ∀ w : Fin 2, (⊤ : SimpleGraph (Fin 2)).toDigraph.outDegree w = 1 := fun w ↦ by
      rw [← natCard_adj_subtype_eq_outDegree]
      have heq : Nat.card {z : Fin 2 // (⊤ : SimpleGraph (Fin 2)).toDigraph.Adj w z} =
          Nat.card {z : Fin 2 // z ≠ w} :=
        Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ by rw [toDigraph_adj, top_adj, ne_comm])
      rw [heq, natCard_subtype_ne]; simp
    simp [hdeg]
  let mkHom : Fin 2 × Fin 2 → (twoEdgeForest →g (⊤ : SimpleGraph (Fin 2))) := fun ab ↦
    { toFun := fun i ↦ match i with | 0 => ab.1 | 1 => 1 - ab.1 | 2 => ab.2 | 3 => 1 - ab.2
      map_rel' := by
        intro u v huv
        fin_cases u <;> fin_cases v <;> simp only [twoEdgeForest, sup_adj, edge_adj] at huv <;>
          (try contradiction) <;> rcases ab with ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;> decide }
  have hinj : Function.Injective mkHom := by
    intro ab₁ ab₂ h
    have h0 : ab₁.1 = ab₂.1 := by simpa [mkHom] using DFunLike.congr_fun h 0
    have h2 : ab₁.2 = ab₂.2 := by simpa [mkHom] using DFunLike.congr_fun h 2
    exact Prod.ext h0 h2
  have hle : 4 ≤ Nat.card (twoEdgeForest →g (⊤ : SimpleGraph (Fin 2))) :=
    calc
      4 = Nat.card (Fin 2 × Fin 2) := by rw [Nat.card_eq_fintype_card]; decide
      _ ≤ Nat.card (twoEdgeForest →g (⊤ : SimpleGraph (Fin 2))) :=
        Nat.card_le_card_of_injective mkHom hinj
  omega

end Sharpness

end SimpleGraph
