module

public import PaperLib.Combinatorics.Graph.CartesianProduct.Indexed
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases

/-!
# Sabidussi--Vizing Unique Prime Factorization Theorem for Multigraphs

This module proves the Sabidussi--Vizing existence and unique prime factorization theorem for
finite connected loopless multigraphs with respect to the Cartesian box product `Graph.boxProd`,
together with concrete prime/composite witnesses and a looped-multigraph sharpness counterexample:

1. **Existence of Prime Factorization (`Graph.exists_prime_factorization`)**:
   - By strong induction on $|V(G)|$ together with finite-type canonical transfer
     (`Graph.transferEquiv`), every finite connected loopless multigraph $G$ decomposes as an
     iterated Cartesian box product of finite connected loopless prime multigraphs.
2. **Fiber Rectangles, Geodesic Convexity, and Prime Factor Divisibility
   (`Graph.prime_factor_dvd_boxProd`)**:
   - Using metric distance additivity on underlying simple graphs
     (`PaperLib.SimpleGraph.dist_boxProd`), every $A$-fiber under an isomorphism
     $\Phi : A \square B \simeq_g C \square D$ projects
     to a product rectangle $V_C(b) \times V_D(b)$ in $C \square D$ (`fiber_rect_of_iso`).
   - Primeness of $A$ forces each fiber $A$-layer to be constant in either $C$ or $D$; geodesic
     quadrilateral inequalities propagate this coordinate choice globally across all $b \in V(B)$
     and cut out a finite connected loopless quotient multigraph $Q$ such that either
     $C \simeq_g A \square Q$ and $B \simeq_g Q \square D$, or $D \simeq_g A \square Q$ and
     $B \simeq_g C \square Q$.
3. **Sabidussi--Vizing Uniqueness (`Graph.sabidussi_vizing`, `Graph.sabidussi_vizing_piBoxProd`)**:
   - Induction on prime factor lists using `Graph.prime_factor_dvd_boxProd` proves that any two
     prime factorizations $L_1$ and $L_2$ of isomorphic finite connected loopless multigraphs
     are permutations of each other up to pairwise multigraph isomorphism.
4. **Prime/Composite Witnesses and Looplessness Sharpness
   (`Graph.isPrime_ofSimpleGraph_top_fin_two`, `Graph.cycleFourIsoBoxProd`,
   `Graph.not_isPrime_ofSimpleGraph_cycleGraph_four`,
   `Graph.not_perm_edgelessLoopedFactorization`)**:
   - Establishes primeness of $K_2$, composite decomposition $C_4 \simeq_g K_2 \square K_2$, and
     the $6$-vertex looped multigraph counterexample realizing
     $(1 + x^3)(1 + x + x^2) = (1 + x)(1 + x^2 + x^4)$.

## Main declarations

* `Graph.exists_prime_factorization`
* `Graph.prime_factor_dvd_boxProd`
* `Graph.sabidussi_vizing`, `Graph.sabidussi_vizing_piBoxProd`
* `Graph.isPrime_ofSimpleGraph_top_fin_two`, `Graph.cycleFourIsoBoxProd`,
  `Graph.not_isPrime_ofSimpleGraph_cycleGraph_four`
* `Graph.edgelessLooped`, `Graph.edgelessLoopedFactorizationIso`,
  `Graph.not_perm_edgelessLoopedFactorization`

## References

* A. D. Mednykh, I. A. Mednykh, G. K. Sokolova, *One can hear a discrete rectangular torus*,
  arXiv:2411.18120 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph

namespace Graph

section SabidussiVizing

universe u v

private lemma boxProdList_props (L : List (Σ (V E : Type), Graph V E))
    (hL : ∀ P ∈ L, Finite V(P.2.2) ∧ Finite E(P.2.2) ∧
      P.2.2.Connected ∧ P.2.2.Loopless ∧ P.2.2.IsPrime) :
    Finite V((boxProdList L).2.2) ∧ Finite E((boxProdList L).2.2) ∧
      (boxProdList L).2.2.Connected ∧ (boxProdList L).2.2.Loopless :=
  ⟨(finite_boxProdList L fun P h ↦ ⟨(hL P h).1, (hL P h).2.1⟩).1,
   (finite_boxProdList L fun P h ↦ ⟨(hL P h).1, (hL P h).2.1⟩).2,
   connected_boxProdList L fun P h ↦ (hL P h).2.2.1,
   loopless_boxProdList L fun P h ↦ (hL P h).2.2.2.1⟩

private lemma subsingleton_of_card_le_one {α : Type*} {S : Set α} [Finite S]
    (h : Nat.card S ≤ 1) : S.Subsingleton :=
  Set.ncard_le_one_iff_subsingleton.mp (Nat.card_coe_set_eq S ▸ h)

private lemma card_le_one_of_subsingleton {α : Type*} {S : Set α} [Finite S]
    (h : S.Subsingleton) : Nat.card S ≤ 1 :=
  Nat.card_coe_set_eq S ▸ Set.ncard_le_one_iff_subsingleton.mpr h

private noncomputable def isoNoEdgeSingletonOfCardEqOne {V E : Type*} (G : Graph V E)
    (hfinite : Finite V(G)) (hconn : G.Connected) (hloop : G.Loopless)
    (hcard : Nat.card V(G) = 1) :
    G ≃g Graph.noEdge ({()} : Set Unit) Empty := by
  classical
  have _ := hfinite
  have _ := hloop
  have hsub : V(G).Subsingleton := subsingleton_of_card_le_one hcard.le
  let v₀ : V := hconn.nonempty.some
  have hv₀ : v₀ ∈ V(G) := hconn.nonempty.choose_spec
  have hEempty : E(G) = ∅ := by
    ext e; simp only [mem_empty_iff_false, iff_false]; intro he
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    rw [hsub hxy.left_mem hv₀, hsub hxy.right_mem hv₀] at hxy
    exact G.not_isLoopAt e v₀ hxy
  exact
    { vertexEquiv :=
        { toFun := fun _ ↦ ⟨(), Set.mem_singleton ()⟩
          invFun := fun _ ↦ ⟨v₀, hv₀⟩
          left_inv := fun x ↦ Subtype.ext (hsub hv₀ x.property)
          right_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
      edgeEquiv :=
        { toFun := fun e ↦ False.elim (by rw [hEempty] at e; exact e.property)
          invFun := fun e ↦ Empty.elim e.val
          left_inv := fun e ↦ False.elim (by rw [hEempty] at e; exact e.property)
          right_inv := fun e ↦ Empty.elim e.val }
      map_isLink_iff := fun e _ _ ↦ False.elim (by rw [hEempty] at e; exact e.property) }

private lemma loopless_of_loopless_boxProd_left {α₁ β₁ α₂ β₂ : Type*}
    (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) (hne : V(G₂).Nonempty)
    [(G₁ □ G₂).Loopless] : G₁.Loopless :=
  ⟨fun e₁ x hx ↦ let ⟨b, hb⟩ := hne
    (G₁ □ G₂).not_isLoopAt (.inl (e₁, b)) (x, b) ⟨rfl, rfl, hb, hx⟩⟩

private lemma loopless_of_loopless_boxProd_right {α₁ β₁ α₂ β₂ : Type*}
    (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) (hne : V(G₁).Nonempty)
    [(G₁ □ G₂).Loopless] : G₂.Loopless :=
  ⟨fun e₂ y hy ↦ let ⟨a, ha⟩ := hne
    (G₁ □ G₂).not_isLoopAt (.inr (a, e₂)) (a, y) ⟨rfl, rfl, ha, hy⟩⟩

private lemma exists_prime_factorization_type :
    ∀ (n : ℕ) {V E : Type} (G : Graph V E) [Finite V(G)] [Finite E(G)],
      Nat.card V(G) = n → G.Connected → G.Loopless →
      ∃ L : List (Σ (V E : Type), Graph V E),
        (∀ P ∈ L, Finite V(P.2.2) ∧ Finite E(P.2.2) ∧
          P.2.2.Connected ∧ P.2.2.Loopless ∧ P.2.2.IsPrime) ∧
        Nonempty (G ≃g (boxProdList L).2.2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V E G _ _ hn hconn hloop
    have hpos : 0 < Nat.card V(G) := Nat.card_pos_iff.mpr ⟨hconn.nonempty.coe_sort, inferInstance⟩
    rcases lt_trichotomy n 1 with hlt | rfl | hgt
    · omega
    · exact ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h),
        ⟨(isoNoEdgeSingletonOfCardEqOne G ‹_› hconn hloop hn).trans boxProdListNilIso.symm⟩⟩
    · by_cases hprime : G.IsPrime
      · refine ⟨[⟨V, E, G⟩], fun P hP ↦ ?_, ⟨(boxProdListSingleton ⟨V, E, G⟩).symm⟩⟩
        rw [List.mem_singleton.mp hP]
        exact ⟨inferInstance, inferInstance, hconn, hloop, hprime⟩
      · have hnot : ¬ ∀ {α₁ β₁ α₂ β₂ : Type} (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂),
            Nonempty (G ≃g G₁ □ G₂) → Nat.card V(G₁) = 1 ∨ Nat.card V(G₂) = 1 :=
          fun h ↦ hprime ⟨hn ▸ hgt, h⟩
        push Not at hnot
        obtain ⟨α₁, β₁, α₂, β₂, G₁, G₂, ⟨Φ⟩, hne₁, hne₂⟩ := hnot
        obtain ⟨_, _, _, _⟩ := finite_factors_of_iso_boxProd hpos Φ
        have hconn₁₂ : (G₁ □ G₂).Connected :=
          connected_iff_toSimpleGraph_connected.mpr
            ((isoToSimpleGraphIso Φ).connected_iff.mp
              (connected_iff_toSimpleGraph_connected.mp hconn))
        obtain ⟨hconn₁, hconn₂⟩ := (connected_boxProd_iff G₁ G₂).mp hconn₁₂
        have _ : (G₁ □ G₂).Loopless := (isoLooplessIff Φ).mp hloop
        have hloop₁ : G₁.Loopless := loopless_of_loopless_boxProd_left G₁ G₂ hconn₂.nonempty
        have hloop₂ : G₂.Loopless := loopless_of_loopless_boxProd_right G₁ G₂ hconn₁.nonempty
        have hpos₁ : 0 < Nat.card V(G₁) :=
          Nat.card_pos_iff.mpr ⟨hconn₁.nonempty.coe_sort, inferInstance⟩
        have hpos₂ : 0 < Nat.card V(G₂) :=
          Nat.card_pos_iff.mpr ⟨hconn₂.nonempty.coe_sort, inferInstance⟩
        have h2₁ : 2 ≤ Nat.card V(G₁) := by omega
        have h2₂ : 2 ≤ Nat.card V(G₂) := by omega
        have hmul : Nat.card V(G₁) * Nat.card V(G₂) = n := by
          rw [← Nat.card_prod, ← Nat.card_congr (boxProdVertexEquiv G₁ G₂),
            ← Φ.card_vertexSet_eq, hn]
        obtain ⟨L₁, hL₁, ⟨Φ₁⟩⟩ := ih (Nat.card V(G₁)) (by nlinarith) G₁ rfl hconn₁ hloop₁
        obtain ⟨L₂, hL₂, ⟨Φ₂⟩⟩ := ih (Nat.card V(G₂)) (by nlinarith) G₂ rfl hconn₂ hloop₂
        refine ⟨L₁ ++ L₂, fun P hP ↦ ?_,
          ⟨Φ.trans ((Φ₁.boxProd Φ₂).trans (boxProdListAppend L₁ L₂).symm)⟩⟩
        rcases List.mem_append.mp hP with h | h
        · exact hL₁ P h
        · exact hL₂ P h

/-- **Existence of Prime Factorization**: every finite connected loopless multigraph admits a
decomposition into a finite list of finite connected loopless prime multigraphs. -/
theorem exists_prime_factorization {α : Type u} {β : Type v} (G : Graph α β)
    [Finite V(G)] [Finite E(G)] (hconn : G.Connected) (hloop : G.Loopless) :
    ∃ L : List (Σ (V E : Type), Graph V E),
      (∀ P ∈ L, Finite V(P.2.2) ∧ Finite E(P.2.2) ∧
        P.2.2.Connected ∧ P.2.2.Loopless ∧ P.2.2.IsPrime) ∧
      Nonempty (G ≃g (boxProdList L).2.2) := by
  classical
  let Φ₀ := transferEquivIso G (Finite.equivFin V(G)) (Finite.equivFin E(G))
  let G₀ := transferEquiv G (Finite.equivFin V(G)) (Finite.equivFin E(G))
  have hconn₀ : G₀.Connected :=
    connected_iff_toSimpleGraph_connected.mpr
      ((isoToSimpleGraphIso Φ₀).connected_iff.mp (connected_iff_toSimpleGraph_connected.mp hconn))
  have hloop₀ : G₀.Loopless := (isoLooplessIff Φ₀).mp hloop
  obtain ⟨L, hL, ⟨Ψ⟩⟩ := exists_prime_factorization_type (Nat.card V(G₀)) G₀ rfl hconn₀ hloop₀
  exact ⟨L, hL, ⟨Φ₀.trans Ψ⟩⟩

private def isoCopyRight {α β α' β' : Type*} {G : Graph α β} {H₁ H₂ : Graph α' β'}
    (Φ : G ≃g H₁) (h : H₁ = H₂) : G ≃g H₂ where
  vertexEquiv := Φ.vertexEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [h])
  edgeEquiv := Φ.edgeEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ by rw [h])
  map_isLink_iff := fun e x y ↦ by
    obtain rfl := h; exact Φ.map_isLink_iff e x y

private noncomputable def induceSingletonLooplessIso {α β : Type*} (G : Graph α β)
    [G.Loopless] {b : α} (hb : b ∈ V(G)) :
    G.induce ({b} : Set α) ≃g Graph.noEdge ({()} : Set Unit) Empty :=
  have _ : Nonempty V(G.induce ({b} : Set α)) := ⟨⟨b, rfl⟩⟩
  isoNoEdgeSingletonOfCardEqOne (G.induce {b})
    (Set.Finite.to_subtype (Set.finite_singleton b))
    (connected_iff_toSimpleGraph_connected.mpr (SimpleGraph.Connected.mk fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
      obtain rfl : x = y := hx.trans hy.symm; exact SimpleGraph.Reachable.refl _))
    (‹G.Loopless›.anti (G.induce_le (singleton_subset_iff.mpr hb)))
    (@Nat.card_coe_set_eq α ({b} : Set α) ▸ Set.ncard_singleton b)

private noncomputable def induceBoxProdSingletonRightIso {α₁ β₁ α₂ β₂ : Type*}
    (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) [G₂.Loopless]
    {S₁ : Set α₁} (hS₁ : S₁ ⊆ V(G₁)) {b : α₂} (hb : b ∈ V(G₂)) :
    (G₁ □ G₂).induce (S₁ ×ˢ ({b} : Set α₂)) ≃g G₁.induce S₁ :=
  (induceBoxProdIso G₁ G₂ hS₁ (singleton_subset_iff.mpr hb)).symm.trans
    ((Iso.boxProd (Iso.refl _) (induceSingletonLooplessIso G₂ hb)).trans
      (boxProdUnitRight (G₁.induce S₁)))

private noncomputable def induceBoxProdSingletonLeftIso {α₁ β₁ α₂ β₂ : Type*}
    (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂) [G₁.Loopless]
    {a : α₁} (ha : a ∈ V(G₁)) {S₂ : Set α₂} (hS₂ : S₂ ⊆ V(G₂)) :
    (G₁ □ G₂).induce (({a} : Set α₁) ×ˢ S₂) ≃g G₂.induce S₂ :=
  (induceBoxProdIso G₁ G₂ (singleton_subset_iff.mpr ha) hS₂).symm.trans
    ((Iso.boxProd (induceSingletonLooplessIso G₁ ha) (Iso.refl _)).trans
      (boxProdUnitLeft (G₂.induce S₂)))

private lemma fiber_rect_of_iso {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hG₁ : G₁.Connected) (hG₂ : G₂.Connected) (hH₁ : H₁.Connected) (hH₂ : H₂.Connected)
    (f : G₁ □ G₂ ≃g H₁ □ H₂) (b : V₂) :
    {p : W₁ × W₂ | ∃ a : V₁, f (a, b) = p} =
      {c : W₁ | ∃ a : V₁, (f (a, b)).1 = c} ×ˢ {d : W₂ | ∃ a : V₁, (f (a, b)).2 = d} := by
  ext ⟨c, d⟩
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨⟨a, congrArg Prod.fst ha⟩, ⟨a, congrArg Prod.snd ha⟩⟩, ?_⟩
  rintro ⟨⟨a₁, rfl⟩, ⟨a₂, rfl⟩⟩
  let ab' := f.symm ((f (a₁, b)).1, (f (a₂, b)).2)
  have hab' : f ab' = ((f (a₁, b)).1, (f (a₂, b)).2) := f.apply_symm_apply _
  have hdist : ∀ x y : V₁ × V₂, G₁.dist x.1 y.1 + G₂.dist x.2 y.2 =
      H₁.dist (f x).1 (f y).1 + H₂.dist (f x).2 (f y).2 := fun x y ↦ by
    rw [← PaperLib.SimpleGraph.dist_boxProd hG₁ hG₂,
      ← PaperLib.SimpleGraph.dist_boxProd hH₁ hH₂, f.dist_eq]
  have h1 := hdist (a₁, b) ab'; rw [hab'] at h1
  have h2 := hdist ab' (a₂, b); rw [hab'] at h2
  have h3 := hdist (a₁, b) (a₂, b)
  simp only [SimpleGraph.dist_self, zero_add, add_zero] at h1 h2 h3
  have htri : G₁.dist a₁ a₂ ≤ G₁.dist a₁ ab'.1 + G₁.dist ab'.1 a₂ := hG₁.dist_triangle
  have hbb' : G₂.dist b ab'.2 = 0 := by
    rw [SimpleGraph.dist_comm (u := ab'.2) (v := b)] at h2; omega
  have heq : b = ab'.2 := hG₂.dist_eq_zero_iff.mp hbb'
  have hab_eq : (ab'.1, b) = ab' := Prod.ext rfl heq
  exact ⟨ab'.1, (congrArg f hab_eq).trans hab'⟩

private lemma mem_mapVertexSet_iff_exists {α β α' β' : Type*} {G : Graph α β} {H : Graph α' β'}
    (Φ : G ≃g H) (S : Set α) (y : α') :
    y ∈ Φ.mapVertexSet S ↔ ∃ x ∈ S, ∃ hx : x ∈ V(G), (Φ.vertexEquiv ⟨x, hx⟩ : α') = y := by
  constructor
  · intro hy
    have hyV : y ∈ V(H) := Φ.mapVertexSet_subset_vertexSet S hy
    exact ⟨_, (Φ.mem_mapVertexSet_iff S ⟨y, hyV⟩).mp hy,
      (Φ.vertexEquiv.symm ⟨y, hyV⟩).property, by simp⟩
  · rintro ⟨x, hxS, hxV, rfl⟩
    exact (Φ.mem_mapVertexSet_iff S (Φ.vertexEquiv ⟨x, hxV⟩)).mpr (by simpa using hxS)

private lemma simpleBoxProd_apply_eq {α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ : Type*}
    {A : Graph α₁ β₁} {B : Graph α₂ β₂} {C : Graph α₃ β₃} {D : Graph α₄ β₄}
    (Φ : A □ B ≃g C □ D) {a : V(A)} {b : V(B)} {c : α₃} {d : α₄}
    (h : (Φ.vertexEquiv ⟨(a.val, b.val), ⟨a.property, b.property⟩⟩ : α₃ × α₄) = (c, d)) :
    ((toSimpleGraphBoxProdIso A B).symm.trans
      ((isoToSimpleGraphIso Φ).trans (toSimpleGraphBoxProdIso C D))) (a, b) =
      ⟨⟨c, (h ▸ (Φ.vertexEquiv ⟨(a.val, b.val), ⟨a.property, b.property⟩⟩).property).1⟩,
       ⟨d, (h ▸ (Φ.vertexEquiv ⟨(a.val, b.val), ⟨a.property, b.property⟩⟩).property).2⟩⟩ := by
  ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private lemma mapVertexSet_prod_singleton
    {α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ : Type*}
    (A : Graph α₁ β₁) (B : Graph α₂ β₂) (C : Graph α₃ β₃) (D : Graph α₄ β₄)
    (hAs : A.toSimpleGraph.Connected) (hBs : B.toSimpleGraph.Connected)
    (hCs : C.toSimpleGraph.Connected) (hDs : D.toSimpleGraph.Connected)
    (Φ : A □ B ≃g C □ D) (b : V(B)) :
    let f := (toSimpleGraphBoxProdIso A B).symm.trans
      ((isoToSimpleGraphIso Φ).trans (toSimpleGraphBoxProdIso C D))
    Φ.mapVertexSet (V(A) ×ˢ {(b : α₂)}) =
      {c : α₃ | ∃ a : V(A), ((f (a, b)).1 : α₃) = c} ×ˢ
      {d : α₄ | ∃ a : V(A), ((f (a, b)).2 : α₄) = d} := by
  intro f
  have hrect := fiber_rect_of_iso hAs hBs hCs hDs f b
  ext ⟨c, d⟩
  simp only [mem_mapVertexSet_iff_exists, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨⟨a₁, b₁⟩, ⟨ha₁, rfl⟩, _, hfa⟩
    have h1 := simpleBoxProd_apply_eq Φ (a := ⟨a₁, ha₁⟩) (b := b) hfa
    exact ⟨⟨⟨a₁, ha₁⟩, congrArg (fun p ↦ (p.1 : α₃)) h1⟩,
      ⟨⟨a₁, ha₁⟩, congrArg (fun p ↦ (p.2 : α₄)) h1⟩⟩
  · rintro ⟨⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩
    have hmem : ((f (a₁, b)).1, (f (a₂, b)).2) ∈
        {c' : V(C) | ∃ a : V(A), (f (a, b)).1 = c'} ×ˢ
        {d' : V(D) | ∃ a : V(A), (f (a, b)).2 = d'} := ⟨⟨a₁, rfl⟩, ⟨a₂, rfl⟩⟩
    rw [← hrect] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact ⟨(a.val, b.val), ⟨a.property, rfl⟩, ⟨a.property, b.property⟩, Prod.ext
      ((congrArg (fun p ↦ (p.1 : α₃)) ha).trans ha₁)
      ((congrArg (fun p ↦ (p.2 : α₄)) ha).trans ha₂)⟩

private lemma prime_factor_dvd_boxProd_left
    {α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ : Type*}
    (A : Graph α₁ β₁) (B : Graph α₂ β₂) (C : Graph α₃ β₃) (D : Graph α₄ β₄)
    [Finite V(A)] [Finite E(A)] [Finite V(B)] [Finite E(B)]
    (hA_conn : A.Connected) (hB_conn : B.Connected)
    (hC_conn : C.Connected) (hD_conn : D.Connected)
    [A.Loopless] [B.Loopless] [D.Loopless]
    (hA_prime : A.IsPrime) (Φ : A □ B ≃g C □ D) (b₀ : V(B))
    (hVD₀ : ∀ a₁ a₂ : V(A),
      (Φ.vertexEquiv ((boxProdVertexEquiv A B).symm (a₁, b₀))).val.2 =
      (Φ.vertexEquiv ((boxProdVertexEquiv A B).symm (a₂, b₀))).val.2) :
    ∃ Q : Σ (V E : Type), Graph V E,
      Finite V(Q.2.2) ∧ Finite E(Q.2.2) ∧ Q.2.2.Connected ∧ Q.2.2.Loopless ∧
      Nonempty (C ≃g A □ Q.2.2) ∧ Nonempty (B ≃g Q.2.2 □ D) := by
  classical
  have hAs : A.toSimpleGraph.Connected := connected_iff_toSimpleGraph_connected.mp hA_conn
  have hBs : B.toSimpleGraph.Connected := connected_iff_toSimpleGraph_connected.mp hB_conn
  have hCs : C.toSimpleGraph.Connected := connected_iff_toSimpleGraph_connected.mp hC_conn
  have hDs : D.toSimpleGraph.Connected := connected_iff_toSimpleGraph_connected.mp hD_conn
  let f : A.toSimpleGraph □ B.toSimpleGraph ≃g C.toSimpleGraph □ D.toSimpleGraph :=
    (toSimpleGraphBoxProdIso A B).symm.trans
      ((isoToSimpleGraphIso Φ).trans (toSimpleGraphBoxProdIso C D))
  let VC : V(B) → Set α₃ := fun b ↦ {c | ∃ a : V(A), ((f (a, b)).1 : α₃) = c}
  let VD : V(B) → Set α₄ := fun b ↦ {d | ∃ a : V(A), ((f (a, b)).2 : α₄) = d}
  have hVC_sub : ∀ b, VC b ⊆ V(C) := by rintro b _ ⟨a, rfl⟩; exact (f (a, b)).1.property
  have hVD_sub : ∀ b, VD b ⊆ V(D) := by rintro b _ ⟨a, rfl⟩; exact (f (a, b)).2.property
  have hmap_b : ∀ b : V(B), Φ.mapVertexSet (V(A) ×ˢ {(b : α₂)}) = VC b ×ˢ VD b :=
    mapVertexSet_prod_singleton A B C D hAs hBs hCs hDs Φ
  have hfiber_prime : ∀ b : V(B), Nat.card (VC b) = 1 ∨ Nat.card (VD b) = 1 := by
    intro b
    have hAiso : A ≃g C.induce (VC b) □ D.induce (VD b) :=
      (isoCopyRight (induceBoxProdSingletonRightIso A B Subset.rfl b.property)
        A.induce_vertexSet).symm.trans
        ((isoCopyRight (isoInduce Φ (prod_mono Subset.rfl (singleton_subset_iff.mpr b.property)))
          (congrArg (C □ D).induce (hmap_b b))).trans
          (induceBoxProdIso C D (hVC_sub b) (hVD_sub b)).symm)
    simpa using hA_prime.eq_one_or_eq_one_of_iso ⟨hAiso⟩
  have hdist : ∀ x y : V(A) × V(B),
      A.toSimpleGraph.dist x.1 y.1 + B.toSimpleGraph.dist x.2 y.2 =
        C.toSimpleGraph.dist (f x).1 (f y).1 + D.toSimpleGraph.dist (f x).2 (f y).2 := by
    intro x y
    rw [← PaperLib.SimpleGraph.dist_boxProd hAs hBs,
      ← PaperLib.SimpleGraph.dist_boxProd hCs hDs, f.dist_eq]
  have hVD_all : ∀ b : V(B), Nat.card (VD b) = 1 := by
    intro b
    rcases hfiber_prime b with hVCb | hVDb
    · exfalso
      have hsubC : (VC b).Subsingleton := subsingleton_of_card_le_one hVCb.le
      have hnotsub : ¬ V(A).Subsingleton := fun hsub ↦ by
        have hle := card_le_one_of_subsingleton hsub
        have h2 := hA_prime.1; omega
      rw [Set.not_subsingleton_iff] at hnotsub
      obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := hnotsub
      let va₁ : V(A) := ⟨a₁, ha₁⟩; let va₂ : V(A) := ⟨a₂, ha₂⟩
      have hd_eq : (f (va₁, b₀)).2 = (f (va₂, b₀)).2 := Subtype.ext (hVD₀ va₁ va₂)
      have hc_eq : (f (va₁, b)).1 = (f (va₂, b)).1 := Subtype.ext (hsubC ⟨va₁, rfl⟩ ⟨va₂, rfl⟩)
      have h11 := hdist (va₁, b₀) (va₁, b)
      have h22 := hdist (va₂, b₀) (va₂, b)
      have h12 := hdist (va₁, b₀) (va₂, b)
      have h21 := hdist (va₂, b₀) (va₁, b)
      dsimp only at h11 h22 h12 h21
      simp only [SimpleGraph.dist_self, zero_add] at h11 h22
      rw [← hc_eq, hd_eq] at h12
      rw [hc_eq, ← hd_eq, SimpleGraph.dist_comm (u := va₂) (v := va₁)] at h21
      have hzeroZ : (A.toSimpleGraph.dist va₁ va₂ : ℤ) = 0 := by
        zify at h11 h22 h12 h21; linarith
      exact hne (congrArg Subtype.val (hAs.dist_eq_zero_iff.mp (Int.ofNat.inj hzeroZ)))
    · exact hVDb
  have hgD : ∀ b : V(B), ∃ d : V(D), ∀ a : V(A), (f (a, b)).2 = d := by
    intro b; obtain ⟨a₀⟩ := hA_conn.nonempty.coe_sort
    have hsubD : (VD b).Subsingleton := subsingleton_of_card_le_one (hVD_all b).le
    exact ⟨(f (a₀, b)).2, fun a ↦ Subtype.ext (hsubD ⟨a, rfl⟩ ⟨a₀, rfl⟩)⟩
  choose gD hgD_spec using hgD
  obtain ⟨d₀, hd₀⟩ := hD_conn.nonempty
  let vd₀ : V(D) := ⟨d₀, hd₀⟩
  let B₀ : Set α₂ := {b | ∃ hb : b ∈ V(B), gD ⟨b, hb⟩ = vd₀}
  have hB₀_sub : B₀ ⊆ V(B) := fun _ ⟨hb, _⟩ ↦ hb
  have hmap_C : Φ.mapVertexSet (V(A) ×ˢ B₀) = V(C) ×ˢ ({d₀} : Set α₄) := by
    ext ⟨c, d⟩
    simp only [mem_mapVertexSet_iff_exists, mem_prod, mem_singleton_iff, B₀]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hgb⟩, _, hfab⟩
      have h1 := simpleBoxProd_apply_eq Φ (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hfab
      have h2 : (f (⟨a, ha⟩, ⟨b, hb⟩)).2 = vd₀ := (hgD_spec ⟨b, hb⟩ ⟨a, ha⟩).trans hgb
      exact ⟨(hfab ▸ (Φ.vertexEquiv ⟨(a, b), ⟨ha, hb⟩⟩).property).1,
        (congrArg (fun p ↦ (p.2 : α₄)) h1).symm.trans (congrArg Subtype.val h2)⟩
    · rintro ⟨hc, rfl⟩
      let ab := f.symm (⟨c, hc⟩, vd₀)
      have hfab : f ab = (⟨c, hc⟩, vd₀) := f.apply_symm_apply _
      have hgb : gD ab.2 = vd₀ := (hgD_spec ab.2 ab.1).symm.trans (congrArg Prod.snd hfab)
      exact ⟨(ab.1.val, ab.2.val), ⟨ab.1.property, ab.2.property, hgb⟩,
        ⟨ab.1.property, ab.2.property⟩, Prod.ext
          (congrArg (fun p ↦ (p.1 : α₃)) hfab) (congrArg (fun p ↦ (p.2 : α₄)) hfab)⟩
  let Q₀ : Graph α₂ β₂ := B.induce B₀
  have hC_iso_AQ₀ : C ≃g A □ Q₀ :=
    (isoCopyRight (induceBoxProdSingletonRightIso C D Subset.rfl vd₀.property)
      C.induce_vertexSet).symm.trans
      ((isoCopyRight (isoInduce Φ (prod_mono Subset.rfl hB₀_sub))
        (congrArg (C □ D).induce hmap_C)).symm.trans
        ((induceBoxProdIso A B Subset.rfl hB₀_sub).symm.trans
          (Iso.boxProd (isoCopyRight (Iso.refl _) A.induce_vertexSet) (Iso.refl _))))
  have hQ₀_conn : Q₀.Connected :=
    ((connected_boxProd_iff A Q₀).mp
      (connected_iff_toSimpleGraph_connected.mpr
        ((isoToSimpleGraphIso hC_iso_AQ₀).connected_iff.mp hCs))).2
  have hQ₀_loop : Q₀.Loopless := ‹B.Loopless›.anti (B.induce_le hB₀_sub)
  have _ : Finite V(Q₀) :=
    Finite.of_injective (fun x : V(Q₀) ↦ (⟨x.val, hB₀_sub x.property⟩ : V(B)))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun v : V(B) ↦ v.val) h))
  have _ : Finite E(Q₀) :=
    Finite.of_injective
      (fun e : E(Q₀) ↦ (⟨e.val, (B.induce_le hB₀_sub).edgeSet_mono e.property⟩ : E(B)))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun e : E(B) ↦ e.val) h))
  obtain ⟨a₀⟩ := hA_conn.nonempty.coe_sort
  let f' : B.toSimpleGraph □ A.toSimpleGraph ≃g C.toSimpleGraph □ D.toSimpleGraph :=
    (SimpleGraph.boxProdComm A.toSimpleGraph B.toSimpleGraph).symm.trans f
  have hrect' := fiber_rect_of_iso hBs hAs hCs hDs f' a₀
  let C₀ : Set α₃ := {c | ∃ b : V(B), ((f (a₀, b)).1 : α₃) = c}
  have hC₀_sub : C₀ ⊆ V(C) := by rintro _ ⟨b, rfl⟩; exact (f (a₀, b)).1.property
  have hmap_B : Φ.mapVertexSet ({(a₀ : α₁)} ×ˢ V(B)) = C₀ ×ˢ V(D) := by
    ext ⟨c, d⟩
    simp only [mem_mapVertexSet_iff_exists, mem_prod, mem_singleton_iff, C₀]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨rfl, hb⟩, _, hfab⟩
      have h1 := simpleBoxProd_apply_eq Φ (a := a₀) (b := ⟨b, hb⟩) hfab
      exact ⟨⟨⟨b, hb⟩, congrArg (fun p ↦ (p.1 : α₃)) h1⟩,
        (hfab ▸ (Φ.vertexEquiv ⟨(a₀.val, b), ⟨a₀.property, hb⟩⟩).property).2⟩
    · rintro ⟨⟨b₁, hb₁⟩, hd⟩
      let ab₂ := f.symm ((f (a₀, b₁)).1, ⟨d, hd⟩)
      have hfab₂ : f ab₂ = ((f (a₀, b₁)).1, ⟨d, hd⟩) := f.apply_symm_apply _
      have hd₂ : (f (a₀, ab₂.2)).2 = ⟨d, hd⟩ := by
        rw [hgD_spec ab₂.2 a₀, ← hgD_spec ab₂.2 ab₂.1]; exact congrArg Prod.snd hfab₂
      have hmem : ((f (a₀, b₁)).1, (f (a₀, ab₂.2)).2) ∈
          {c' : V(C) | ∃ b : V(B), (f' (b, a₀)).1 = c'} ×ˢ
          {d' : V(D) | ∃ b : V(B), (f' (b, a₀)).2 = d'} := ⟨⟨b₁, rfl⟩, ⟨ab₂.2, rfl⟩⟩
      rw [← hrect'] at hmem
      obtain ⟨b, hb⟩ := hmem
      exact ⟨(a₀.val, b.val), ⟨rfl, b.property⟩, ⟨a₀.property, b.property⟩, Prod.ext
        ((congrArg (fun p ↦ (p.1 : α₃)) hb).trans hb₁)
        ((congrArg (fun p ↦ (p.2 : α₄)) hb).trans (congrArg Subtype.val hd₂))⟩
  have hmap_a₀B₀ : Φ.mapVertexSet ({(a₀ : α₁)} ×ˢ B₀) = C₀ ×ˢ ({d₀} : Set α₄) := by
    ext ⟨c, d⟩
    simp only [mem_mapVertexSet_iff_exists, mem_prod, mem_singleton_iff, C₀, B₀]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨rfl, hb, hgb⟩, _, hfab⟩
      have h1 := simpleBoxProd_apply_eq Φ (a := a₀) (b := ⟨b, hb⟩) hfab
      have h2 : (f (a₀, ⟨b, hb⟩)).2 = vd₀ := (hgD_spec ⟨b, hb⟩ a₀).trans hgb
      exact ⟨⟨⟨b, hb⟩, congrArg (fun p ↦ (p.1 : α₃)) h1⟩,
        (congrArg (fun p ↦ (p.2 : α₄)) h1).symm.trans (congrArg Subtype.val h2)⟩
    · rintro ⟨⟨b₁, hb₁⟩, hd⟩
      have hmem : (c, d) ∈ Φ.mapVertexSet ({(a₀ : α₁)} ×ˢ V(B)) := by
        rw [hmap_B]; exact ⟨⟨b₁, hb₁⟩, hd ▸ vd₀.property⟩
      obtain ⟨⟨a, b⟩, ⟨rfl, hb⟩, _, hfab⟩ := (mem_mapVertexSet_iff_exists Φ _ _).mp hmem
      have h1 := simpleBoxProd_apply_eq Φ (a := a₀) (b := ⟨b, hb⟩) hfab
      have hd' : (f (a₀, ⟨b, hb⟩)).2 = vd₀ :=
        Subtype.ext ((congrArg (fun p ↦ (p.2 : α₄)) h1).trans hd)
      exact ⟨(a₀.val, b), ⟨rfl, hb, (hgD_spec ⟨b, hb⟩ a₀).symm.trans hd'⟩, ⟨a₀.property, hb⟩, hfab⟩
  have hQ₀_iso_C₀ : Q₀ ≃g C.induce C₀ :=
    (induceBoxProdSingletonLeftIso A B a₀.property hB₀_sub).symm.trans
      ((isoCopyRight (isoInduce Φ (prod_mono (singleton_subset_iff.mpr a₀.property) hB₀_sub))
        (congrArg (C □ D).induce hmap_a₀B₀)).trans
        (induceBoxProdSingletonRightIso C D hC₀_sub vd₀.property))
  have hB_iso_Q₀D : B ≃g Q₀ □ D :=
    (isoCopyRight (induceBoxProdSingletonLeftIso A B a₀.property Subset.rfl)
      B.induce_vertexSet).symm.trans
      ((isoCopyRight (isoInduce Φ (prod_mono (singleton_subset_iff.mpr a₀.property) Subset.rfl))
        (congrArg (C □ D).induce hmap_B)).trans
        ((induceBoxProdIso C D hC₀_sub Subset.rfl).symm.trans
          (Iso.boxProd hQ₀_iso_C₀.symm (isoCopyRight (Iso.refl _) D.induce_vertexSet))))
  let ΦQ := transferEquivIso Q₀ (Finite.equivFin V(Q₀)) (Finite.equivFin E(Q₀))
  let Q : Σ (V E : Type), Graph V E :=
    ⟨Fin (Nat.card V(Q₀)), Fin (Nat.card E(Q₀)),
      transferEquiv Q₀ (Finite.equivFin V(Q₀)) (Finite.equivFin E(Q₀))⟩
  have hQ_conn : Q.2.2.Connected := connected_iff_toSimpleGraph_connected.mpr
    ((isoToSimpleGraphIso ΦQ).connected_iff.mp (connected_iff_toSimpleGraph_connected.mp hQ₀_conn))
  have hQ_loop : Q.2.2.Loopless := (isoLooplessIff ΦQ).mp hQ₀_loop
  exact ⟨Q, inferInstance, inferInstance, hQ_conn, hQ_loop,
    ⟨hC_iso_AQ₀.trans (Iso.boxProd (Iso.refl A) ΦQ)⟩,
    ⟨hB_iso_Q₀D.trans (Iso.boxProd ΦQ (Iso.refl D))⟩⟩

/-- **Prime Factor Divisibility**: if `A, B, C, D` are finite connected loopless multigraphs,
`A` is prime, and `A □ B ≃g C □ D`, then `A` divides `C` or `A` divides `D` via a finite
connected loopless quotient multigraph `Q`. -/
theorem prime_factor_dvd_boxProd
    {α₁ β₁ α₂ β₂ α₃ β₃ α₄ β₄ : Type*}
    (A : Graph α₁ β₁) (B : Graph α₂ β₂) (C : Graph α₃ β₃) (D : Graph α₄ β₄)
    [Finite V(A)] [Finite E(A)] [Finite V(B)] [Finite E(B)]
    (hA_conn : A.Connected) (hB_conn : B.Connected)
    (hC_conn : C.Connected) (hD_conn : D.Connected)
    [A.Loopless] [B.Loopless] [C.Loopless] [D.Loopless]
    (hA_prime : A.IsPrime) (hiso : Nonempty (A □ B ≃g C □ D)) :
    (∃ Q : Σ (V E : Type), Graph V E,
      Finite V(Q.2.2) ∧ Finite E(Q.2.2) ∧ Q.2.2.Connected ∧ Q.2.2.Loopless ∧
      Nonempty (C ≃g A □ Q.2.2) ∧ Nonempty (B ≃g Q.2.2 □ D)) ∨
    (∃ Q : Σ (V E : Type), Graph V E,
      Finite V(Q.2.2) ∧ Finite E(Q.2.2) ∧ Q.2.2.Connected ∧ Q.2.2.Loopless ∧
      Nonempty (D ≃g A □ Q.2.2) ∧ Nonempty (B ≃g C □ Q.2.2)) := by
  classical
  obtain ⟨Φ⟩ := hiso
  obtain ⟨b₀⟩ := hB_conn.nonempty.coe_sort
  have hAs : A.toSimpleGraph.Connected := connected_iff_toSimpleGraph_connected.mp hA_conn
  have hBs : B.toSimpleGraph.Connected := connected_iff_toSimpleGraph_connected.mp hB_conn
  have hCs : C.toSimpleGraph.Connected := connected_iff_toSimpleGraph_connected.mp hC_conn
  have hDs : D.toSimpleGraph.Connected := connected_iff_toSimpleGraph_connected.mp hD_conn
  let f : A.toSimpleGraph □ B.toSimpleGraph ≃g C.toSimpleGraph □ D.toSimpleGraph :=
    (toSimpleGraphBoxProdIso A B).symm.trans
      ((isoToSimpleGraphIso Φ).trans (toSimpleGraphBoxProdIso C D))
  let VC₀ : Set α₃ := {c | ∃ a : V(A), ((f (a, b₀)).1 : α₃) = c}
  let VD₀ : Set α₄ := {d | ∃ a : V(A), ((f (a, b₀)).2 : α₄) = d}
  have hVC₀_sub : VC₀ ⊆ V(C) := by rintro _ ⟨a, rfl⟩; exact (f (a, b₀)).1.property
  have hVD₀_sub : VD₀ ⊆ V(D) := by rintro _ ⟨a, rfl⟩; exact (f (a, b₀)).2.property
  have hmap_b₀ : Φ.mapVertexSet (V(A) ×ˢ {(b₀ : α₂)}) = VC₀ ×ˢ VD₀ :=
    mapVertexSet_prod_singleton A B C D hAs hBs hCs hDs Φ b₀
  have hAiso : A ≃g C.induce VC₀ □ D.induce VD₀ :=
    (isoCopyRight (induceBoxProdSingletonRightIso A B Subset.rfl b₀.property)
      A.induce_vertexSet).symm.trans
      ((isoCopyRight (isoInduce Φ (prod_mono Subset.rfl (singleton_subset_iff.mpr b₀.property)))
        (congrArg (C □ D).induce hmap_b₀)).trans
        (induceBoxProdIso C D hVC₀_sub hVD₀_sub).symm)
  rcases hA_prime.eq_one_or_eq_one_of_iso ⟨hAiso⟩ with hVC | hVD
  · right
    have hsubC : VC₀.Subsingleton := subsingleton_of_card_le_one hVC.le
    let Φ' := Φ.trans (boxProdCommIso C D)
    have hVD' : ∀ a₁ a₂ : V(A),
        (Φ'.vertexEquiv ((boxProdVertexEquiv A B).symm (a₁, b₀))).val.2 =
        (Φ'.vertexEquiv ((boxProdVertexEquiv A B).symm (a₂, b₀))).val.2 := by
      intro a₁ a₂
      simp only [Φ', Iso.trans_vertexEquiv, Equiv.trans_apply, boxProdCommIso_vertexEquiv_apply]
      exact hsubC ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
    obtain ⟨Q, hVQ, hEQ, hQc, hQl, hDQ, hBQ⟩ :=
      prime_factor_dvd_boxProd_left A B D C hA_conn hB_conn hD_conn hC_conn hA_prime Φ' b₀ hVD'
    exact ⟨Q, hVQ, hEQ, hQc, hQl, hDQ, ⟨hBQ.some.trans (boxProdCommIso Q.2.2 C)⟩⟩
  · left
    have hsubD : VD₀.Subsingleton := subsingleton_of_card_le_one hVD.le
    exact prime_factor_dvd_boxProd_left A B C D hA_conn hB_conn hC_conn hD_conn
      hA_prime Φ b₀ (fun a₁ a₂ ↦ hsubD ⟨a₁, rfl⟩ ⟨a₂, rfl⟩)

private lemma exists_mem_iso_of_boxProd_iso_boxProdList :
    ∀ (L : List (Σ (V E : Type), Graph V E)),
      (∀ P ∈ L, Finite V(P.2.2) ∧ Finite E(P.2.2) ∧
        P.2.2.Connected ∧ P.2.2.Loopless ∧ P.2.2.IsPrime) →
      ∀ (A Q : Σ (V E : Type), Graph V E),
        Finite V(A.2.2) → Finite E(A.2.2) → A.2.2.Connected → A.2.2.Loopless → A.2.2.IsPrime →
        Finite V(Q.2.2) → Finite E(Q.2.2) → Q.2.2.Connected → Q.2.2.Loopless →
        Nonempty ((boxProdList L).2.2 ≃g A.2.2 □ Q.2.2) →
        ∃ (P : Σ (V E : Type), Graph V E) (L' : List (Σ (V E : Type), Graph V E)),
          L.Perm (P :: L') ∧ Nonempty (A.2.2 ≃g P.2.2) ∧
          Nonempty (Q.2.2 ≃g (boxProdList L').2.2)
  | [], _, A, Q, _, _, _, _, hAp, _, _, hQc, _, ⟨Φ⟩ => by
    exfalso
    have hcard : Nat.card V((boxProdList []).2.2) = Nat.card V(A.2.2) * Nat.card V(Q.2.2) := by
      rw [Φ.card_vertexSet_eq, Nat.card_congr (boxProdVertexEquiv A.2.2 Q.2.2), Nat.card_prod]
    have h1 : Nat.card V((boxProdList ([] : List (Σ V E : Type, Graph V E))).2.2) = 1 := by
      rw [boxProdList_nil, vertexSet_noEdge, Nat.card_coe_set_eq, Set.ncard_singleton]
    have h2 : 2 ≤ Nat.card V(A.2.2) := hAp.1
    have hpos : 0 < Nat.card V(Q.2.2) :=
      Nat.card_pos_iff.mpr ⟨hQc.nonempty.coe_sort, inferInstance⟩
    nlinarith
  | P :: rest, hL, A, Q, hVA, hEA, hAc, hAl, hAp, hVQ, hEQ, hQc, hQl, ⟨Φ⟩ => by
    obtain ⟨_, _, hPc, _, hPp⟩ := hL P List.mem_cons_self
    have hrest : ∀ R ∈ rest, Finite V(R.2.2) ∧ Finite E(R.2.2) ∧
        R.2.2.Connected ∧ R.2.2.Loopless ∧ R.2.2.IsPrime :=
      fun R hR ↦ hL R (List.mem_cons_of_mem P hR)
    obtain ⟨_, _, hcrest, _⟩ := boxProdList_props rest hrest
    rcases prime_factor_dvd_boxProd A.2.2 Q.2.2 P.2.2 (boxProdList rest).2.2
        hAc hQc hPc hcrest hAp ⟨Φ.symm⟩ with
      ⟨R, _, _, hRc, hRl, ⟨ΦP⟩, ⟨ΦQ⟩⟩ | ⟨R, _, _, hRc, hRl, ⟨Φrest⟩, ⟨ΦQ⟩⟩
    · rcases hPp.eq_one_or_eq_one_of_iso ⟨ΦP⟩ with hA1 | hR1
      · have hA2 := hAp.1; omega
      · have hRunit := isoNoEdgeSingletonOfCardEqOne R.2.2 ‹_› hRc hRl hR1
        exact ⟨P, rest, List.Perm.refl _,
          ⟨(boxProdUnitRight A.2.2).symm.trans
            ((Iso.boxProd (Iso.refl _) hRunit.symm).trans ΦP.symm)⟩,
          ⟨ΦQ.trans ((Iso.boxProd hRunit (Iso.refl _)).trans
            (boxProdUnitLeft (boxProdList rest).2.2))⟩⟩
    · obtain ⟨P', rest', hperm, ⟨hAP'⟩, ⟨hRrest'⟩⟩ :=
        exists_mem_iso_of_boxProd_iso_boxProdList rest hrest A R hVA hEA hAc hAl hAp
          ‹_› ‹_› hRc hRl ⟨Φrest⟩
      exact ⟨P', P :: rest', (hperm.cons P).trans (List.Perm.swap P' P rest'), ⟨hAP'⟩,
        ⟨ΦQ.trans (Iso.boxProd (Iso.refl P.2.2) hRrest')⟩⟩

private lemma sabidussi_vizing_aux :
    ∀ (L₁ L₂ : List (Σ (V E : Type), Graph V E)),
      (∀ P ∈ L₁, Finite V(P.2.2) ∧ Finite E(P.2.2) ∧
        P.2.2.Connected ∧ P.2.2.Loopless ∧ P.2.2.IsPrime) →
      (∀ P ∈ L₂, Finite V(P.2.2) ∧ Finite E(P.2.2) ∧
        P.2.2.Connected ∧ P.2.2.Loopless ∧ P.2.2.IsPrime) →
      Nonempty ((boxProdList L₁).2.2 ≃g (boxProdList L₂).2.2) →
      ∃ L₁' : List (Σ (V E : Type), Graph V E),
        L₁.Perm L₁' ∧
        List.Forall₂ (fun P Q : Σ (V E : Type), Graph V E ↦ Nonempty (P.2.2 ≃g Q.2.2)) L₁' L₂
  | [], [], _, _, _ => ⟨[], List.Perm.refl _, List.Forall₂.nil⟩
  | [], C :: rest₂, _, hL₂, ⟨Φ⟩ => by
    exfalso
    obtain ⟨_, _, _, _, hCp⟩ := hL₂ C List.mem_cons_self
    obtain ⟨hVrest₂, _, hcrest₂, _⟩ :=
      boxProdList_props rest₂ fun R hR ↦ hL₂ R (List.mem_cons_of_mem C hR)
    have hcard : 1 = Nat.card V(C.2.2) * Nat.card V((boxProdList rest₂).2.2) := by
      have h1 : Nat.card V((boxProdList ([] : List (Σ V E : Type, Graph V E))).2.2) = 1 := by
        rw [boxProdList_nil, vertexSet_noEdge, Nat.card_coe_set_eq, Set.ncard_singleton]
      rw [← h1, Φ.card_vertexSet_eq, boxProdList_cons,
        Nat.card_congr (boxProdVertexEquiv C.2.2 (boxProdList rest₂).2.2), Nat.card_prod]
    have h2 : 2 ≤ Nat.card V(C.2.2) := hCp.1
    have hpos : 0 < Nat.card V((boxProdList rest₂).2.2) :=
      Nat.card_pos_iff.mpr ⟨hcrest₂.nonempty.coe_sort, hVrest₂⟩
    nlinarith
  | A :: rest₁, [], hL₁, _, ⟨Φ⟩ => by
    exfalso
    obtain ⟨_, _, _, _, hAp⟩ := hL₁ A List.mem_cons_self
    obtain ⟨hVrest₁, _, hcrest₁, _⟩ :=
      boxProdList_props rest₁ fun R hR ↦ hL₁ R (List.mem_cons_of_mem A hR)
    have hcard : Nat.card V(A.2.2) * Nat.card V((boxProdList rest₁).2.2) = 1 := by
      have h1 : Nat.card V((boxProdList ([] : List (Σ V E : Type, Graph V E))).2.2) = 1 := by
        rw [boxProdList_nil, vertexSet_noEdge, Nat.card_coe_set_eq, Set.ncard_singleton]
      rw [← h1, ← Φ.card_vertexSet_eq, boxProdList_cons,
        Nat.card_congr (boxProdVertexEquiv A.2.2 (boxProdList rest₁).2.2), Nat.card_prod]
    have h2 : 2 ≤ Nat.card V(A.2.2) := hAp.1
    have hpos : 0 < Nat.card V((boxProdList rest₁).2.2) :=
      Nat.card_pos_iff.mpr ⟨hcrest₁.nonempty.coe_sort, hVrest₁⟩
    nlinarith
  | A :: rest₁, C :: rest₂, hL₁, hL₂, ⟨Φ⟩ => by
    obtain ⟨hVA, hEA, hAc, hAl, hAp⟩ := hL₁ A List.mem_cons_self
    obtain ⟨hVC, hEC, hCc, hCl, hCp⟩ := hL₂ C List.mem_cons_self
    have hrest₁ : ∀ R ∈ rest₁, Finite V(R.2.2) ∧ Finite E(R.2.2) ∧
        R.2.2.Connected ∧ R.2.2.Loopless ∧ R.2.2.IsPrime :=
      fun R hR ↦ hL₁ R (List.mem_cons_of_mem A hR)
    have hrest₂ : ∀ R ∈ rest₂, Finite V(R.2.2) ∧ Finite E(R.2.2) ∧
        R.2.2.Connected ∧ R.2.2.Loopless ∧ R.2.2.IsPrime :=
      fun R hR ↦ hL₂ R (List.mem_cons_of_mem C hR)
    obtain ⟨_, _, hcrest₁, _⟩ := boxProdList_props rest₁ hrest₁
    obtain ⟨_, _, hcrest₂, _⟩ := boxProdList_props rest₂ hrest₂
    rcases prime_factor_dvd_boxProd A.2.2 (boxProdList rest₁).2.2 C.2.2 (boxProdList rest₂).2.2
        hAc hcrest₁ hCc hcrest₂ hAp ⟨Φ⟩ with
      ⟨Q, _, _, hQc, hQl, ⟨ΦC⟩, ⟨Φrest₁⟩⟩ | ⟨Q, _, _, hQc, hQl, ⟨Φrest₂⟩, ⟨Φrest₁⟩⟩
    · rcases hCp.eq_one_or_eq_one_of_iso ⟨ΦC⟩ with hA1 | hQ1
      · have hA2 := hAp.1; omega
      · have hQunit := isoNoEdgeSingletonOfCardEqOne Q.2.2 ‹_› hQc hQl hQ1
        have hAC : A.2.2 ≃g C.2.2 :=
          (boxProdUnitRight A.2.2).symm.trans
            ((Iso.boxProd (Iso.refl _) hQunit.symm).trans ΦC.symm)
        have hrest : (boxProdList rest₁).2.2 ≃g (boxProdList rest₂).2.2 :=
          Φrest₁.trans ((Iso.boxProd hQunit (Iso.refl _)).trans
            (boxProdUnitLeft (boxProdList rest₂).2.2))
        obtain ⟨rest₁', hperm, hforall⟩ := sabidussi_vizing_aux rest₁ rest₂ hrest₁ hrest₂ ⟨hrest⟩
        exact ⟨A :: rest₁', hperm.cons A, List.Forall₂.cons ⟨hAC⟩ hforall⟩
    · obtain ⟨P, rest₂', hperm₂, ⟨hAP⟩, ⟨hQrest₂'⟩⟩ :=
        exists_mem_iso_of_boxProd_iso_boxProdList rest₂ hrest₂ A Q hVA hEA hAc hAl hAp
          ‹_› ‹_› hQc ‹_› ⟨Φrest₂⟩
      have hCrest₂' : ∀ R ∈ C :: rest₂', Finite V(R.2.2) ∧ Finite E(R.2.2) ∧
          R.2.2.Connected ∧ R.2.2.Loopless ∧ R.2.2.IsPrime := by
        intro R hR
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact ⟨hVC, hEC, hCc, hCl, hCp⟩
        · exact hrest₂ R (hperm₂.symm.subset (List.mem_cons_of_mem P hR'))
      have hiso_rest : (boxProdList rest₁).2.2 ≃g (boxProdList (C :: rest₂')).2.2 :=
        Φrest₁.trans (Iso.boxProd (Iso.refl C.2.2) hQrest₂')
      obtain ⟨rest₁', hperm₁, hforall⟩ :=
        sabidussi_vizing_aux rest₁ (C :: rest₂') hrest₁ hCrest₂' ⟨hiso_rest⟩
      have hforall' : List.Forall₂
          (fun P Q : Σ (V E : Type), Graph V E ↦ Nonempty (P.2.2 ≃g Q.2.2))
          (A :: rest₁') (P :: C :: rest₂') :=
        List.Forall₂.cons ⟨hAP⟩ hforall
      have hperm₂' : (P :: C :: rest₂').Perm (C :: rest₂) :=
        ((List.Perm.swap C P rest₂').trans (hperm₂.symm.cons C))
      obtain ⟨L₁', hforall_out, hperm_out⟩ :=
        List.perm_comp_forall₂ hperm₂'.symm hforall'.flip
      exact ⟨L₁', (hperm₁.cons A).trans hperm_out.symm, hforall_out.flip⟩

private lemma exists_shrinkList_iso.{w} :
    ∀ (L : List (Σ (V E : Type w), Graph V E)),
      (∀ P ∈ L, Finite V(P.2.2) ∧ Finite E(P.2.2) ∧
        P.2.2.Connected ∧ P.2.2.Loopless ∧ P.2.2.IsPrime) →
      ∃ M : List (Σ (V E : Type), Graph V E),
        (∀ Q ∈ M, Finite V(Q.2.2) ∧ Finite E(Q.2.2) ∧
          Q.2.2.Connected ∧ Q.2.2.Loopless ∧ Q.2.2.IsPrime) ∧
        List.Forall₂
          (fun (P : Σ (V E : Type w), Graph V E) (Q : Σ (V E : Type), Graph V E) ↦
            Nonempty (P.2.2 ≃g Q.2.2))
          L M ∧
        Nonempty ((boxProdList L).2.2 ≃g (boxProdList M).2.2)
  | [], _ =>
    ⟨[], fun _ h ↦ False.elim (List.not_mem_nil h), .nil,
      ⟨boxProdListNilIso.trans boxProdListNilIso.symm⟩⟩
  | P :: Ps, hL => by
    classical
    obtain ⟨hVP, hEP, hPc, hPl, hPp⟩ := hL P List.mem_cons_self
    obtain ⟨M, hM, hfor, ⟨Φrest⟩⟩ :=
      exists_shrinkList_iso Ps fun R hR ↦ hL R (List.mem_cons_of_mem P hR)
    let Q : Σ (V E : Type), Graph V E :=
      ⟨Fin (Nat.card V(P.2.2)), Fin (Nat.card E(P.2.2)),
        transferEquiv P.2.2 (Finite.equivFin V(P.2.2)) (Finite.equivFin E(P.2.2))⟩
    have ΦP : P.2.2 ≃g Q.2.2 :=
      transferEquivIso P.2.2 (Finite.equivFin V(P.2.2)) (Finite.equivFin E(P.2.2))
    have hQ : Finite V(Q.2.2) ∧ Finite E(Q.2.2) ∧
        Q.2.2.Connected ∧ Q.2.2.Loopless ∧ Q.2.2.IsPrime :=
      ⟨inferInstance, inferInstance,
        connected_iff_toSimpleGraph_connected.mpr
          ((isoToSimpleGraphIso ΦP).connected_iff.mp
            (connected_iff_toSimpleGraph_connected.mp hPc)),
        (isoLooplessIff ΦP).mp hPl, ΦP.isPrime_iff.mp hPp⟩
    refine ⟨Q :: M, fun R hR ↦ ?_, .cons ⟨ΦP⟩ hfor, ⟨ΦP.boxProd Φrest⟩⟩
    rcases List.mem_cons.mp hR with rfl | hRM
    · exact hQ
    · exact hM R hRM

private lemma forall₂_iso_symm.{w₁, w₂} :
    ∀ {xs : List (Σ (V E : Type w₁), Graph V E)}
      {ys : List (Σ (V E : Type w₂), Graph V E)},
      List.Forall₂
        (fun (P : Σ (V E : Type w₁), Graph V E) (Q : Σ (V E : Type w₂), Graph V E) ↦
          Nonempty (P.2.2 ≃g Q.2.2))
        xs ys →
      List.Forall₂
        (fun (Q : Σ (V E : Type w₂), Graph V E) (P : Σ (V E : Type w₁), Graph V E) ↦
          Nonempty (Q.2.2 ≃g P.2.2))
        ys xs
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons ⟨h⟩ t => .cons ⟨h.symm⟩ (forall₂_iso_symm t)

private lemma forall₂_iso_trans.{w₁, w₂, w₃} :
    ∀ {xs : List (Σ (V E : Type w₁), Graph V E)}
      {ys : List (Σ (V E : Type w₂), Graph V E)}
      {zs : List (Σ (V E : Type w₃), Graph V E)},
      List.Forall₂
        (fun (P : Σ (V E : Type w₁), Graph V E) (Q : Σ (V E : Type w₂), Graph V E) ↦
          Nonempty (P.2.2 ≃g Q.2.2))
        xs ys →
      List.Forall₂
        (fun (P : Σ (V E : Type w₂), Graph V E) (Q : Σ (V E : Type w₃), Graph V E) ↦
          Nonempty (P.2.2 ≃g Q.2.2))
        ys zs →
      List.Forall₂
        (fun (P : Σ (V E : Type w₁), Graph V E) (Q : Σ (V E : Type w₃), Graph V E) ↦
          Nonempty (P.2.2 ≃g Q.2.2))
        xs zs
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons ⟨h₁⟩ t₁, .cons ⟨h₂⟩ t₂ =>
    .cons ⟨h₁.trans h₂⟩ (forall₂_iso_trans t₁ t₂)

/-- **Sabidussi--Vizing Unique Prime Factorization Theorem**: if two lists `L₁` and `L₂` of
finite connected loopless prime multigraphs (in arbitrary universes `u₁` and `u₂`) have isomorphic
Cartesian box products, then `L₁` admits a permutation `L₁'` whose entries are pairwise isomorphic
to those of `L₂`. -/
theorem sabidussi_vizing.{u₁, u₂}
    (L₁ : List (Σ (V E : Type u₁), Graph V E))
    (L₂ : List (Σ (V E : Type u₂), Graph V E))
    (hL₁ : ∀ P ∈ L₁, Finite V(P.2.2) ∧ Finite E(P.2.2) ∧
      P.2.2.Connected ∧ P.2.2.Loopless ∧ P.2.2.IsPrime)
    (hL₂ : ∀ P ∈ L₂, Finite V(P.2.2) ∧ Finite E(P.2.2) ∧
      P.2.2.Connected ∧ P.2.2.Loopless ∧ P.2.2.IsPrime)
    (hiso : Nonempty ((boxProdList L₁).2.2 ≃g (boxProdList L₂).2.2)) :
    ∃ L₁' : List (Σ (V E : Type u₁), Graph V E),
      L₁.Perm L₁' ∧
      List.Forall₂
        (fun (P : Σ (V E : Type u₁), Graph V E) (Q : Σ (V E : Type u₂), Graph V E) ↦
          Nonempty (P.2.2 ≃g Q.2.2))
        L₁' L₂ := by
  obtain ⟨Φ⟩ := hiso
  obtain ⟨M₁, hM₁, hfor₁, ⟨Ψ₁⟩⟩ := exists_shrinkList_iso.{u₁} L₁ hL₁
  obtain ⟨M₂, hM₂, hfor₂, ⟨Ψ₂⟩⟩ := exists_shrinkList_iso.{u₂} L₂ hL₂
  obtain ⟨M₁', hpermM, hforM⟩ :=
    sabidussi_vizing_aux M₁ M₂ hM₁ hM₂ ⟨Ψ₁.symm.trans (Φ.trans Ψ₂)⟩
  obtain ⟨L₁', hfor_rev, hperm_rev⟩ := List.perm_comp_forall₂ hpermM.symm hfor₁.flip
  refine ⟨L₁', hperm_rev.symm, ?_⟩
  exact forall₂_iso_trans hfor_rev.flip (forall₂_iso_trans hforM (forall₂_iso_symm hfor₂))

private lemma perm_index_equiv {α : Type*} :
    ∀ {L₁ L₂ : List α}, L₁.Perm L₂ →
      ∃ σ : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, L₁[i] = L₂[σ i]
  | _, _, .nil => ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | _, _, .cons x (l₁ := l₁) (l₂ := l₂) hp => by
    obtain ⟨σ, hσ⟩ := perm_index_equiv hp
    refine ⟨{
      toFun := Fin.cases 0 (fun i ↦ (σ i).succ)
      invFun := Fin.cases 0 (fun j ↦ (σ.symm j).succ)
      left_inv := fun i ↦ Fin.cases rfl (fun k ↦ by simp) i
      right_inv := fun j ↦ Fin.cases rfl (fun k ↦ by simp) j }, fun i ↦ ?_⟩
    refine Fin.cases rfl (fun k ↦ ?_) i
    simpa using hσ k
  | _, _, .swap x y l => by
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | k, hk⟩
    · simp [Equiv.swap_apply_left]
    · simp [Equiv.swap_apply_right]
    · have h0 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ 0 := by simp [Fin.ext_iff]
      have h1 : (⟨k + 2, hk⟩ : Fin (l.length + 2)) ≠ 1 := by simp [Fin.ext_iff]
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  | _, _, .trans h₁ h₂ => by
    obtain ⟨σ₁, hσ₁⟩ := perm_index_equiv h₁
    obtain ⟨σ₂, hσ₂⟩ := perm_index_equiv h₂
    exact ⟨σ₁.trans σ₂, fun i ↦ (hσ₁ i).trans (hσ₂ (σ₁ i))⟩

private lemma piBoxProd_iso_boxProdList_ofFn :
    ∀ (r : ℕ) {α : Fin r → Type*} {β : Fin r → Type*}
      (P : ∀ i, Graph (α i) (β i)) (Q : Fin r → Σ (V E : Type), Graph V E),
      (∀ i, Nonempty (P i ≃g (Q i).2.2)) →
      Nonempty (piBoxProd P ≃g (boxProdList (List.ofFn Q)).2.2)
  | 0, _, _, P, _, _ => ⟨(piBoxProdFinZeroIso P).trans boxProdListNilIso.symm⟩
  | r + 1, _, _, P, Q, hPQ => by
    rw [List.ofFn_succ', List.concat_eq_append]
    obtain ⟨Φinit⟩ := piBoxProd_iso_boxProdList_ofFn r (Fin.init P) (Fin.init Q)
      (fun i ↦ hPQ i.castSucc)
    obtain ⟨Φlast⟩ := hPQ (Fin.last r)
    have hsplit : (boxProdList (List.ofFn (Fin.init Q) ++ [Q (Fin.last r)])).2.2 ≃g
        (boxProdList (List.ofFn (Fin.init Q))).2.2 □ (Q (Fin.last r)).2.2 :=
      (boxProdListAppend _ _).trans
        (Iso.boxProd (Iso.refl _) (boxProdListSingleton _))
    exact ⟨(piBoxProdFinSuccIso P).trans
      ((Iso.boxProd Φinit Φlast).trans hsplit.symm)⟩

/-- **Sabidussi--Vizing Unique Prime Factorization for Indexed Box Products**: if two finite
families `P₁ : ∀ i : Fin r, Graph (α₁ i) (β₁ i)` and `P₂ : ∀ j : Fin s, Graph (α₂ j) (β₂ j)` of
finite connected loopless prime multigraphs (in arbitrary universes) have isomorphic indexed
Cartesian box products, then there is a bijection `σ : Fin r ≃ Fin s` such that `P₁ i ≃g P₂ (σ i)`
for every `i : Fin r`. -/
theorem sabidussi_vizing_piBoxProd.{u₁, v₁, u₂, v₂}
    {r s : ℕ} {α₁ : Fin r → Type u₁} {β₁ : Fin r → Type v₁}
    {α₂ : Fin s → Type u₂} {β₂ : Fin s → Type v₂}
    (P₁ : ∀ i, Graph (α₁ i) (β₁ i)) (P₂ : ∀ j, Graph (α₂ j) (β₂ j))
    [∀ i, Finite V(P₁ i)] [∀ i, Finite E(P₁ i)]
    [∀ j, Finite V(P₂ j)] [∀ j, Finite E(P₂ j)]
    (hP₁ : ∀ i, (P₁ i).Connected ∧ (P₁ i).Loopless ∧ (P₁ i).IsPrime)
    (hP₂ : ∀ j, (P₂ j).Connected ∧ (P₂ j).Loopless ∧ (P₂ j).IsPrime)
    (hiso : Nonempty (piBoxProd P₁ ≃g piBoxProd P₂)) :
    ∃ σ : Fin r ≃ Fin s, ∀ i : Fin r, Nonempty (P₁ i ≃g P₂ (σ i)) := by
  classical
  obtain ⟨Φ⟩ := hiso
  let Q₁ : Fin r → Σ (V E : Type), Graph V E := fun i ↦
    ⟨Fin (Nat.card V(P₁ i)), Fin (Nat.card E(P₁ i)),
      transferEquiv (P₁ i) (Finite.equivFin V(P₁ i)) (Finite.equivFin E(P₁ i))⟩
  let Q₂ : Fin s → Σ (V E : Type), Graph V E := fun j ↦
    ⟨Fin (Nat.card V(P₂ j)), Fin (Nat.card E(P₂ j)),
      transferEquiv (P₂ j) (Finite.equivFin V(P₂ j)) (Finite.equivFin E(P₂ j))⟩
  have hΨ₁ : ∀ i, P₁ i ≃g (Q₁ i).2.2 := fun i ↦
    transferEquivIso (P₁ i) (Finite.equivFin V(P₁ i)) (Finite.equivFin E(P₁ i))
  have hΨ₂ : ∀ j, P₂ j ≃g (Q₂ j).2.2 := fun j ↦
    transferEquivIso (P₂ j) (Finite.equivFin V(P₂ j)) (Finite.equivFin E(P₂ j))
  obtain ⟨Ω₁⟩ := piBoxProd_iso_boxProdList_ofFn r P₁ Q₁ fun i ↦ ⟨hΨ₁ i⟩
  obtain ⟨Ω₂⟩ := piBoxProd_iso_boxProdList_ofFn s P₂ Q₂ fun j ↦ ⟨hΨ₂ j⟩
  have hLQ₁ : ∀ X ∈ List.ofFn Q₁, Finite V(X.2.2) ∧ Finite E(X.2.2) ∧
      X.2.2.Connected ∧ X.2.2.Loopless ∧ X.2.2.IsPrime := by
    intro X hX; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
    exact ⟨inferInstance, inferInstance,
      connected_iff_toSimpleGraph_connected.mpr ((isoToSimpleGraphIso (hΨ₁ i)).connected_iff.mp
        (connected_iff_toSimpleGraph_connected.mp (hP₁ i).1)),
      (isoLooplessIff (hΨ₁ i)).mp (hP₁ i).2.1, (hΨ₁ i).isPrime_iff.mp (hP₁ i).2.2⟩
  have hLQ₂ : ∀ Y ∈ List.ofFn Q₂, Finite V(Y.2.2) ∧ Finite E(Y.2.2) ∧
      Y.2.2.Connected ∧ Y.2.2.Loopless ∧ Y.2.2.IsPrime := by
    intro Y hY; obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hY
    exact ⟨inferInstance, inferInstance,
      connected_iff_toSimpleGraph_connected.mpr ((isoToSimpleGraphIso (hΨ₂ j)).connected_iff.mp
        (connected_iff_toSimpleGraph_connected.mp (hP₂ j).1)),
      (isoLooplessIff (hΨ₂ j)).mp (hP₂ j).2.1, (hΨ₂ j).isPrime_iff.mp (hP₂ j).2.2⟩
  obtain ⟨L₁', hperm, hforall⟩ := sabidussi_vizing (List.ofFn Q₁) (List.ofFn Q₂) hLQ₁ hLQ₂
    ⟨Ω₁.symm.trans (Φ.trans Ω₂)⟩
  obtain ⟨σ₀, hσ₀⟩ := perm_index_equiv hperm
  have hlen₂ : L₁'.length = s := hforall.length_eq.trans (List.length_ofFn (f := Q₂))
  let σ : Fin r ≃ Fin s :=
    (Fin.castOrderIso (List.length_ofFn (f := Q₁)).symm).toEquiv.trans
      (σ₀.trans (Fin.castOrderIso hlen₂).toEquiv)
  refine ⟨σ, fun i ↦ ?_⟩
  let i₀ : Fin (List.ofFn Q₁).length := ⟨i.val, by simp⟩
  have hidx₂ : (σ₀ i₀).val < (List.ofFn Q₂).length :=
    ((σ₀ i₀).isLt.trans_eq hlen₂).trans_eq (List.length_ofFn (f := Q₂)).symm
  have hrel := (List.forall₂_iff_get.mp hforall).2 (σ₀ i₀).val (σ₀ i₀).isLt hidx₂
  have hL : L₁'.get ⟨(σ₀ i₀).val, (σ₀ i₀).isLt⟩ = Q₁ i := by
    change L₁'[σ₀ i₀] = Q₁ i
    rw [← hσ₀ i₀]
    simp [i₀]
  have hR : (List.ofFn Q₂).get ⟨(σ₀ i₀).val, hidx₂⟩ = Q₂ (σ i) := by
    rw [List.get_ofFn]
    exact congrArg Q₂ (Fin.ext rfl)
  rw [hL, hR] at hrel
  obtain ⟨Θ⟩ := hrel
  exact ⟨(hΨ₁ i).trans (Θ.trans (hΨ₂ (σ i)).symm)⟩

end SabidussiVizing

section SharpnessAndExamples

/-- The complete multigraph $K_2$ on `Fin 2` is prime. -/
theorem isPrime_ofSimpleGraph_top_fin_two :
    (Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))).IsPrime := by
  refine isPrime_of_prime_card _ ?_
  have hcard : Nat.card V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))) = 2 := by
    rw [vertexSet_ofSimpleGraph, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  rw [hcard]; exact Nat.prime_two

private def cycleFourToPair : Fin 4 → Fin 2 × Fin 2
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (1, 1) | 3 => (0, 1)

private def cycleFourOfPair : Fin 2 × Fin 2 → Fin 4
  | (0, 0) => 0 | (1, 0) => 1 | (1, 1) => 2 | (0, 1) => 3

private lemma cycleFour_boxProd_adj (u v : Fin 4) :
    ((cycleFourToPair u).1 ≠ (cycleFourToPair v).1 ∧
        (cycleFourToPair u).2 = (cycleFourToPair v).2 ∨
      (cycleFourToPair u).1 = (cycleFourToPair v).1 ∧
        (cycleFourToPair u).2 ≠ (cycleFourToPair v).2) ↔
      (SimpleGraph.cycleGraph 4).Adj u v := by
  fin_cases u <;> fin_cases v <;> decide

/-- The $4$-cycle $C_4$ is isomorphic to $K_2 \square K_2$. -/
noncomputable def cycleFourIsoBoxProd :
    Graph.ofSimpleGraph (SimpleGraph.cycleGraph 4) ≃g
      Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) □
        Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) :=
  isoOfSimpleVertexEquiv _ _
    { toFun := fun x ↦ ⟨cycleFourToPair x.val, ⟨trivial, trivial⟩⟩
      invFun := fun y ↦ ⟨cycleFourOfPair y.val, trivial⟩
      left_inv := by rintro ⟨x, _⟩; fin_cases x <;> rfl
      right_inv := by rintro ⟨⟨a, b⟩, _⟩; fin_cases a <;> fin_cases b <;> rfl }
    (fun ⟨u, _⟩ ⟨v, _⟩ ↦ by
      simp only [boxProd_adj_iff, ofSimpleGraph_adj_iff, SimpleGraph.top_adj,
        vertexSet_ofSimpleGraph, mem_univ, and_true, true_and]
      exact cycleFour_boxProd_adj u v)

/-- The $4$-cycle $C_4 \simeq_g K_2 \square K_2$ is not prime. -/
theorem not_isPrime_ofSimpleGraph_cycleGraph_four :
    ¬ (Graph.ofSimpleGraph (SimpleGraph.cycleGraph 4)).IsPrime := by
  intro hp
  rcases hp.eq_one_or_eq_one_of_iso ⟨cycleFourIsoBoxProd⟩ with h | h <;>
    · have hcard : Nat.card V(Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))) = 2 := by
        rw [vertexSet_ofSimpleGraph, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
      omega

/-- Edgeless multigraph on `Fin n` carrying `loops i` loops at each vertex `i : Fin n`. -/
@[expose]
def edgelessLooped {n : ℕ} (loops : Fin n → ℕ) :
    Graph (Fin n) (Σ i : Fin n, Fin (loops i)) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := x = e.1 ∧ y = e.1
  isLink_symm _ _ := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := Or.inl (h1.1.trans h2.1.symm)
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e.1, e.1, rfl, rfl⟩, fun _ ↦ mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

/-- Link characterization for `Graph.edgelessLooped`. -/
@[simp] theorem edgelessLooped_isLink {n : ℕ} (loops : Fin n → ℕ)
    (e : Σ i : Fin n, Fin (loops i)) (x y : Fin n) :
    (edgelessLooped loops).IsLink e x y ↔ x = e.1 ∧ y = e.1 :=
  Iff.rfl

private lemma edgelessLooped_isPrime {n : ℕ} (loops : Fin n → ℕ) (hn : n.Prime) :
    (edgelessLooped loops).IsPrime := by
  refine isPrime_of_prime_card _ ?_
  have hV : V(edgelessLooped loops) = Set.univ := rfl
  rwa [Nat.card_coe_set_eq, hV, Set.ncard_univ, Nat.card_fin]

private lemma edgelessLooped_card_edgeSet {n : ℕ} (loops : Fin n → ℕ) :
    Nat.card E(edgelessLooped loops) = Fintype.card (Σ i : Fin n, Fin (loops i)) := by
  have hE : E(edgelessLooped loops) = Set.univ := rfl
  rw [Nat.card_coe_set_eq, hE, Set.ncard_univ, Nat.card_eq_fintype_card]

private def loopedSixVertexEquiv : Fin 2 × Fin 3 ≃ Fin 2 × Fin 3 where
  toFun
    | (0, 0) => (0, 0) | (0, 1) => (1, 0) | (0, 2) => (0, 1)
    | (1, 0) => (1, 1) | (1, 1) => (0, 2) | (1, 2) => (1, 2)
  invFun
    | (0, 0) => (0, 0) | (1, 0) => (0, 1) | (0, 1) => (0, 2)
    | (1, 1) => (1, 0) | (0, 2) => (1, 1) | (1, 2) => (1, 2)
  left_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  right_inv := by rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

private abbrev ELoopedLHS :=
  ((Σ i : Fin 2, Fin (![0, 3] i)) × Fin 3) ⊕ (Fin 2 × (Σ j : Fin 3, Fin (![0, 1, 2] j)))

private abbrev ELoopedRHS :=
  ((Σ i : Fin 2, Fin (![0, 1] i)) × Fin 3) ⊕ (Fin 2 × (Σ j : Fin 3, Fin (![0, 2, 4] j)))

private def loopedLoc {f : Fin 2 → ℕ} {g : Fin 3 → ℕ} :
    ((Σ i : Fin 2, Fin (f i)) × Fin 3) ⊕ (Fin 2 × (Σ j : Fin 3, Fin (g j))) → Fin 2 × Fin 3
  | .inl (⟨i, _⟩, b) => (i, b)
  | .inr (a, ⟨j, _⟩) => (a, j)

private lemma edgelessLooped_boxProd_isLink {f : Fin 2 → ℕ} {g : Fin 3 → ℕ}
    (e : ((Σ i : Fin 2, Fin (f i)) × Fin 3) ⊕ (Fin 2 × (Σ j : Fin 3, Fin (g j))))
    (x y : Fin 2 × Fin 3) :
    (edgelessLooped f □ edgelessLooped g).IsLink e x y ↔
      x = loopedLoc e ∧ y = loopedLoc e := by
  rcases e with ⟨⟨i, _⟩, b⟩ | ⟨a, ⟨j, _⟩⟩ <;>
    simp only [boxProd_isLink_inl, boxProd_isLink_inr, edgelessLooped, loopedLoc, mem_univ,
      Prod.ext_iff] <;> tauto

private def loopedEdgeForward : ELoopedLHS → ELoopedRHS
  | .inl (⟨0, k⟩, _) => Fin.elim0 k
  | .inl (⟨1, ⟨0, _⟩⟩, 0) => .inl (⟨1, ⟨0, by decide⟩⟩, 1)
  | .inl (⟨1, ⟨1, _⟩⟩, 0) => .inr (1, ⟨1, ⟨0, by decide⟩⟩)
  | .inl (⟨1, ⟨2, _⟩⟩, 0) => .inr (1, ⟨1, ⟨1, by decide⟩⟩)
  | .inl (⟨1, ⟨0, _⟩⟩, 1) => .inr (0, ⟨2, ⟨0, by decide⟩⟩)
  | .inl (⟨1, ⟨1, _⟩⟩, 1) => .inr (0, ⟨2, ⟨1, by decide⟩⟩)
  | .inl (⟨1, ⟨2, _⟩⟩, 1) => .inr (0, ⟨2, ⟨2, by decide⟩⟩)
  | .inl (⟨1, ⟨0, _⟩⟩, 2) => .inl (⟨1, ⟨0, by decide⟩⟩, 2)
  | .inl (⟨1, ⟨1, _⟩⟩, 2) => .inr (1, ⟨2, ⟨0, by decide⟩⟩)
  | .inl (⟨1, ⟨2, _⟩⟩, 2) => .inr (1, ⟨2, ⟨1, by decide⟩⟩)
  | .inr (_, ⟨0, k⟩) => Fin.elim0 k
  | .inr (0, ⟨1, ⟨0, _⟩⟩) => .inl (⟨1, ⟨0, by decide⟩⟩, 0)
  | .inr (1, ⟨1, ⟨0, _⟩⟩) => .inr (0, ⟨2, ⟨3, by decide⟩⟩)
  | .inr (0, ⟨2, ⟨0, _⟩⟩) => .inr (0, ⟨1, ⟨0, by decide⟩⟩)
  | .inr (0, ⟨2, ⟨1, _⟩⟩) => .inr (0, ⟨1, ⟨1, by decide⟩⟩)
  | .inr (1, ⟨2, ⟨0, _⟩⟩) => .inr (1, ⟨2, ⟨2, by decide⟩⟩)
  | .inr (1, ⟨2, ⟨1, _⟩⟩) => .inr (1, ⟨2, ⟨3, by decide⟩⟩)

private def loopedEdgeBackward : ELoopedRHS → ELoopedLHS
  | .inl (⟨0, k⟩, _) => Fin.elim0 k
  | .inl (⟨1, ⟨0, _⟩⟩, 0) => .inr (0, ⟨1, ⟨0, by decide⟩⟩)
  | .inl (⟨1, ⟨0, _⟩⟩, 1) => .inl (⟨1, ⟨0, by decide⟩⟩, 0)
  | .inl (⟨1, ⟨0, _⟩⟩, 2) => .inl (⟨1, ⟨0, by decide⟩⟩, 2)
  | .inr (_, ⟨0, k⟩) => Fin.elim0 k
  | .inr (0, ⟨1, ⟨0, _⟩⟩) => .inr (0, ⟨2, ⟨0, by decide⟩⟩)
  | .inr (0, ⟨1, ⟨1, _⟩⟩) => .inr (0, ⟨2, ⟨1, by decide⟩⟩)
  | .inr (1, ⟨1, ⟨0, _⟩⟩) => .inl (⟨1, ⟨1, by decide⟩⟩, 0)
  | .inr (1, ⟨1, ⟨1, _⟩⟩) => .inl (⟨1, ⟨2, by decide⟩⟩, 0)
  | .inr (0, ⟨2, ⟨0, _⟩⟩) => .inl (⟨1, ⟨0, by decide⟩⟩, 1)
  | .inr (0, ⟨2, ⟨1, _⟩⟩) => .inl (⟨1, ⟨1, by decide⟩⟩, 1)
  | .inr (0, ⟨2, ⟨2, _⟩⟩) => .inl (⟨1, ⟨2, by decide⟩⟩, 1)
  | .inr (0, ⟨2, ⟨3, _⟩⟩) => .inr (1, ⟨1, ⟨0, by decide⟩⟩)
  | .inr (1, ⟨2, ⟨0, _⟩⟩) => .inl (⟨1, ⟨1, by decide⟩⟩, 2)
  | .inr (1, ⟨2, ⟨1, _⟩⟩) => .inl (⟨1, ⟨2, by decide⟩⟩, 2)
  | .inr (1, ⟨2, ⟨2, _⟩⟩) => .inr (1, ⟨2, ⟨0, by decide⟩⟩)
  | .inr (1, ⟨2, ⟨3, _⟩⟩) => .inr (1, ⟨2, ⟨1, by decide⟩⟩)

/-- Sharpness counterexample realizing $(1 + x^3)(1 + x + x^2) = (1 + x)(1 + x^2 + x^4)$ on
$6$-vertex looped multigraphs: `A₁ □ B₁ ≃g A₂ □ B₂` with prime factors whose factorizations
are not permutable up to isomorphism. -/
def edgelessLoopedFactorizationIso :
    edgelessLooped ![0, 3] □ edgelessLooped ![0, 1, 2] ≃g
      edgelessLooped ![0, 1] □ edgelessLooped ![0, 2, 4] where
  vertexEquiv :=
    { toFun := fun x ↦ ⟨loopedSixVertexEquiv x.val, ⟨mem_univ _, mem_univ _⟩⟩
      invFun := fun y ↦ ⟨loopedSixVertexEquiv.symm y.val, ⟨mem_univ _, mem_univ _⟩⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (loopedSixVertexEquiv.left_inv x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (loopedSixVertexEquiv.right_inv y) }
  edgeEquiv :=
    { toFun := fun e ↦ ⟨loopedEdgeForward e.val, by
        rcases loopedEdgeForward e.val with ⟨⟨i, k⟩, b⟩ | ⟨a, ⟨j, k⟩⟩
        · exact Or.inl ⟨(⟨i, k⟩, b), ⟨mem_univ _, mem_univ _⟩, rfl⟩
        · exact Or.inr ⟨(a, ⟨j, k⟩), ⟨mem_univ _, mem_univ _⟩, rfl⟩⟩
      invFun := fun e' ↦ ⟨loopedEdgeBackward e'.val, by
        rcases loopedEdgeBackward e'.val with ⟨⟨i, k⟩, b⟩ | ⟨a, ⟨j, k⟩⟩
        · exact Or.inl ⟨(⟨i, k⟩, b), ⟨mem_univ _, mem_univ _⟩, rfl⟩
        · exact Or.inr ⟨(a, ⟨j, k⟩), ⟨mem_univ _, mem_univ _⟩, rfl⟩⟩
      left_inv := by
        rintro ⟨⟨⟨i, k⟩, b⟩ | ⟨a, ⟨j, k⟩⟩, _⟩
        · fin_cases i
          · exact Fin.elim0 k
          · fin_cases k <;> fin_cases b <;> rfl
        · fin_cases j
          · exact Fin.elim0 k
          · fin_cases a <;> fin_cases k <;> rfl
          · fin_cases a <;> fin_cases k <;> rfl
      right_inv := by
        rintro ⟨⟨⟨i, k⟩, b⟩ | ⟨a, ⟨j, k⟩⟩, _⟩
        · fin_cases i
          · exact Fin.elim0 k
          · fin_cases k; fin_cases b <;> rfl
        · fin_cases j
          · exact Fin.elim0 k
          · fin_cases a <;> fin_cases k <;> rfl
          · fin_cases a <;> fin_cases k <;> rfl }
  map_isLink_iff := by
    rintro e ⟨x, _⟩ ⟨y, _⟩
    simp only [edgelessLooped_boxProd_isLink, Equiv.coe_fn_mk]
    have hloc : loopedLoc (loopedEdgeForward e.val) = loopedSixVertexEquiv (loopedLoc e.val) := by
      rcases e with ⟨⟨⟨i, k⟩, b⟩ | ⟨a, ⟨j, k⟩⟩, _⟩
      · fin_cases i
        · exact Fin.elim0 k
        · fin_cases k <;> fin_cases b <;> rfl
      · fin_cases j
        · exact Fin.elim0 k
        · fin_cases a <;> fin_cases k <;> rfl
        · fin_cases a <;> fin_cases k <;> rfl
    rw [hloc, loopedSixVertexEquiv.injective.eq_iff, loopedSixVertexEquiv.injective.eq_iff]

/-- The two prime factorizations `[1 + x^3, 1 + x + x^2]` and `[1 + x, 1 + x^2 + x^4]` have
isomorphic products yet are not permutable up to isomorphism. -/
theorem not_perm_edgelessLoopedFactorization :
    let A₁ : Σ (V E : Type), Graph V E := ⟨_, _, edgelessLooped ![0, 3]⟩
    let B₁ : Σ (V E : Type), Graph V E := ⟨_, _, edgelessLooped ![0, 1, 2]⟩
    let A₂ : Σ (V E : Type), Graph V E := ⟨_, _, edgelessLooped ![0, 1]⟩
    let B₂ : Σ (V E : Type), Graph V E := ⟨_, _, edgelessLooped ![0, 2, 4]⟩
    A₁.2.2.IsPrime ∧ B₁.2.2.IsPrime ∧ A₂.2.2.IsPrime ∧ B₂.2.2.IsPrime ∧
    Nonempty ((boxProdList [A₁, B₁]).2.2 ≃g (boxProdList [A₂, B₂]).2.2) ∧
    ¬ ∃ L₁' : List (Σ (V E : Type), Graph V E),
      [A₁, B₁].Perm L₁' ∧
      List.Forall₂
        (fun P Q : Σ (V E : Type), Graph V E ↦ Nonempty (P.2.2 ≃g Q.2.2)) L₁' [A₂, B₂] := by
  intro A₁ B₁ A₂ B₂
  refine ⟨edgelessLooped_isPrime _ Nat.prime_two, edgelessLooped_isPrime _ Nat.prime_three,
    edgelessLooped_isPrime _ Nat.prime_two, edgelessLooped_isPrime _ Nat.prime_three,
    ⟨(Iso.boxProd (Iso.refl _) (boxProdListSingleton B₁)).trans
      (edgelessLoopedFactorizationIso.trans
        (Iso.boxProd (Iso.refl _) (boxProdListSingleton B₂).symm))⟩, ?_⟩
  rintro ⟨L₁', hperm, hforall⟩
  rcases L₁' with _ | ⟨X, _ | ⟨Y, _ | ⟨Z, zs⟩⟩⟩
  · have := hperm.length_eq; simp at this
  · have := hperm.length_eq; simp at this
  · rcases hforall with _ | ⟨⟨Φ₁⟩, _ | ⟨⟨Φ₂⟩, _⟩⟩
    have hmem : A₁ ∈ [X, Y] := hperm.subset List.mem_cons_self
    have hEA₁ : Nat.card E(A₁.2.2) = 3 := by rw [edgelessLooped_card_edgeSet]; decide
    have hEA₂ : Nat.card E(A₂.2.2) = 1 := by rw [edgelessLooped_card_edgeSet]; decide
    have hEB₂ : Nat.card E(B₂.2.2) = 6 := by rw [edgelessLooped_card_edgeSet]; decide
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have := Φ₁.card_edgeSet_eq; omega
    · obtain rfl := List.mem_singleton.mp hmem'
      have := Φ₂.card_edgeSet_eq; omega
  · have := hperm.length_eq; simp at this

end SharpnessAndExamples

end Graph
