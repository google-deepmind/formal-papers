module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fin.Tuple.Basic

/-!
# OR Products, Indexed OR Products, and OR Powers of Simple Graphs

The binary graph OR product `SimpleGraph.orProd`, the indexed OR product `SimpleGraph.piOrProd`,
and the $n$-fold OR power `SimpleGraph.orPow` on Mathlib's `SimpleGraph`, together with their
structural isomorphisms, coloring compositions, and independent-set factorizations.

## Main declarations

- `SimpleGraph.orProd`, `SimpleGraph.orProd_def`, `SimpleGraph.orProd_adj`,
  `SimpleGraph.orProd_mono`, `SimpleGraph.bot_orProd_adj`, `SimpleGraph.orProd_bot_adj`,
  `SimpleGraph.top_orProd_top`.
- `SimpleGraph.piOrProd`, `SimpleGraph.piOrProd_def`, `SimpleGraph.piOrProd_adj`,
  `SimpleGraph.piOrProd_mono`, `SimpleGraph.orPow`, `SimpleGraph.orPow_def`,
  `SimpleGraph.orPow_adj`, `SimpleGraph.orPow_zero`, `SimpleGraph.orPow_mono`.
- `SimpleGraph.Iso.orProdComm`, `SimpleGraph.Iso.orProdAssoc`, `SimpleGraph.Iso.orProdCongr`,
  `SimpleGraph.Iso.piOrProdCongr`, `SimpleGraph.Iso.piOrProdSigma`, `SimpleGraph.Iso.orPowOne`,
  `SimpleGraph.Iso.orPowAdd`, `SimpleGraph.Iso.orPowSucc`, `SimpleGraph.Iso.orPowCongr`.
- `SimpleGraph.Coloring.orProd`, `SimpleGraph.Coloring.piOrProd`,
  `SimpleGraph.Coloring.disjointUnion`.
- `SimpleGraph.isIndepSet_orProd_iff`, `SimpleGraph.isIndepSet_prod_orProd`,
  `SimpleGraph.isIndepSet_pi_piOrProd`, `SimpleGraph.indepNum_orProd`,
  `SimpleGraph.cycleGraph_four_orProd_witness`.

## References

* Nicolas Charpenay, Maël le Treust, Aline Roumy, *Optimal Zero-Error Coding for Computing under
  Pairwise Shared Side Information*, arXiv:2211.03649 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

/-! ### 1. Binary OR Product, Indexed OR Product, and OR Powers -/

section OrProduct

variable {U V V' V₁ V₂ W W' : Type*}

/-- The **OR product** $G \vee H$ of simple graphs `G` and `H` on `V × W`: two pairs are adjacent
if and only if their first coordinates are adjacent in `G` or their second coordinates are adjacent
in `H`. -/
def orProd (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  Adj x y := G.Adj x.1 y.1 ∨ H.Adj x.2 y.2
  symm := ⟨fun _ _ h ↦ h.imp G.adj_symm H.adj_symm⟩
  loopless := ⟨fun _ h ↦ h.elim (G.loopless.irrefl _) (H.loopless.irrefl _)⟩

/-- Definitional unfolding of `SimpleGraph.orProd`. -/
theorem orProd_def (G : SimpleGraph V) (H : SimpleGraph W) (x y : V × W) :
    (G.orProd H).Adj x y = (G.Adj x.1 y.1 ∨ H.Adj x.2 y.2) := rfl

/-- Adjacency characterization for `SimpleGraph.orProd`. -/
@[simp, grind =] theorem orProd_adj {G : SimpleGraph V} {H : SimpleGraph W} {x y : V × W} :
    (G.orProd H).Adj x y ↔ G.Adj x.1 y.1 ∨ H.Adj x.2 y.2 := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.orProd`. -/
instance instDecidableRelOrProdAdj (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G.orProd H).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (G.Adj x.1 y.1 ∨ H.Adj x.2 y.2)

/-- Monotonicity of `SimpleGraph.orProd`. -/
theorem orProd_mono {G₁ G₂ : SimpleGraph V} {H₁ H₂ : SimpleGraph W} (hG : G₁ ≤ G₂)
    (hH : H₁ ≤ H₂) : G₁.orProd H₁ ≤ G₂.orProd H₂ :=
  fun _ _ h ↦ h.imp (fun hx ↦ hG hx) (fun hy ↦ hH hy)

/-- Adjacency in `(⊥ : SimpleGraph V).orProd H` reduces to adjacency in the second factor. -/
theorem bot_orProd_adj {H : SimpleGraph W} {x y : V × W} :
    ((⊥ : SimpleGraph V).orProd H).Adj x y ↔ H.Adj x.2 y.2 := by simp

/-- Adjacency in `G.orProd (⊥ : SimpleGraph W)` reduces to adjacency in the first factor. -/
theorem orProd_bot_adj {G : SimpleGraph V} {x y : V × W} :
    (G.orProd (⊥ : SimpleGraph W)).Adj x y ↔ G.Adj x.1 y.1 := by simp

/-- The OR product of two complete graphs is the complete graph on the product vertex type. -/
@[simp] theorem top_orProd_top : (⊤ : SimpleGraph V).orProd (⊤ : SimpleGraph W) = ⊤ := by
  ext ⟨v₁, w₁⟩ ⟨v₂, w₂⟩
  simp only [orProd_adj, top_adj, ne_eq, Prod.mk.injEq, not_and]
  tauto

/-- The **indexed OR product** $\bigvee_{i \in \iota} G_i$ of a family of simple graphs
`G : ∀ i, SimpleGraph (W i)` on `∀ i, W i`: two tuples are adjacent iff they are adjacent at some
coordinate `i : ι`. -/
def piOrProd {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i)) :
    SimpleGraph (∀ i, W i) where
  Adj x y := ∃ i : ι, (G i).Adj (x i) (y i)
  symm := ⟨fun _ _ ⟨i, hi⟩ ↦ ⟨i, (G i).adj_symm hi⟩⟩
  loopless := ⟨fun _ ⟨i, hi⟩ ↦ (G i).loopless.irrefl _ hi⟩

/-- Definitional unfolding of `SimpleGraph.piOrProd`. -/
theorem piOrProd_def {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (x y : ∀ i, W i) : (piOrProd G).Adj x y = ∃ i : ι, (G i).Adj (x i) (y i) := rfl

/-- Adjacency characterization for `SimpleGraph.piOrProd`. -/
@[simp, grind =] theorem piOrProd_adj {ι : Type*} {W : ι → Type*}
    {G : ∀ i, SimpleGraph (W i)} {x y : ∀ i, W i} :
    (piOrProd G).Adj x y ↔ ∃ i : ι, (G i).Adj (x i) (y i) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.piOrProd` on a finite index type. -/
instance instDecidableRelPiOrProdAdj {ι : Type*} [Fintype ι] {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (piOrProd G).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (∃ i : ι, (G i).Adj (x i) (y i))

/-- Monotonicity of `SimpleGraph.piOrProd`. -/
theorem piOrProd_mono {ι : Type*} {W : ι → Type*} {G₁ G₂ : ∀ i, SimpleGraph (W i)}
    (h : ∀ i, G₁ i ≤ G₂ i) : piOrProd G₁ ≤ piOrProd G₂ :=
  fun _ _ ⟨i, hi⟩ ↦ ⟨i, h i hi⟩

/-- The **$n$-th OR power** $G^{\vee n}$ on `Fin n → V`: two $n$-tuples are adjacent iff they are
adjacent in `G` at some coordinate `i : Fin n`. -/
def orPow (G : SimpleGraph V) (n : ℕ) : SimpleGraph (Fin n → V) :=
  piOrProd (fun _ : Fin n ↦ G)

/-- Definitional unfolding of `SimpleGraph.orPow`. -/
theorem orPow_def (G : SimpleGraph V) (n : ℕ) :
    G.orPow n = piOrProd (fun _ : Fin n ↦ G) := rfl

/-- Adjacency characterization for `SimpleGraph.orPow`. -/
@[simp, grind =] theorem orPow_adj {G : SimpleGraph V} {n : ℕ} {x y : Fin n → V} :
    (G.orPow n).Adj x y ↔ ∃ i : Fin n, G.Adj (x i) (y i) := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.orPow`. -/
instance instDecidableRelOrPowAdj (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    DecidableRel (G.orPow n).Adj :=
  fun x y ↦ inferInstanceAs <| Decidable (∃ i : Fin n, G.Adj (x i) (y i))

/-- Monotonicity of `SimpleGraph.orPow`. -/
theorem orPow_mono {G H : SimpleGraph V} (h : G ≤ H) (n : ℕ) : G.orPow n ≤ H.orPow n :=
  fun _ _ ⟨i, hi⟩ ↦ ⟨i, h hi⟩

/-- The $0$-th OR power is the edgeless graph on `Fin 0 → V`. -/
@[simp] theorem orPow_zero (G : SimpleGraph V) : G.orPow 0 = ⊥ := by
  ext x y; simp

end OrProduct

/-! ### 2. Structural Graph Isomorphisms -/

section Isomorphisms

variable {U V V' V₁ V₂ W W' : Type*}

/-- Commutativity isomorphism for the OR product: $G \vee H \simeq_g H \vee G$. -/
def Iso.orProdComm (G : SimpleGraph V) (H : SimpleGraph W) :
    G.orProd H ≃g H.orProd G where
  __ := Equiv.prodComm V W
  map_rel_iff' := by simp [or_comm]

/-- Pointwise evaluation of `Iso.orProdComm`. -/
@[simp] theorem Iso.orProdComm_apply (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    Iso.orProdComm G H p = (p.2, p.1) := rfl

/-- Inverse pointwise evaluation of `Iso.orProdComm`. -/
@[simp] theorem Iso.orProdComm_symm_apply (G : SimpleGraph V) (H : SimpleGraph W) (p : W × V) :
    (Iso.orProdComm G H).symm p = (p.2, p.1) := rfl

/-- Associativity isomorphism for the OR product: $(G \vee H) \vee I \simeq_g G \vee (H \vee I)$. -/
def Iso.orProdAssoc (G : SimpleGraph V) (H : SimpleGraph W)
    (I : SimpleGraph U) : (G.orProd H).orProd I ≃g G.orProd (H.orProd I) where
  __ := Equiv.prodAssoc V W U
  map_rel_iff' := by simp [or_assoc]

/-- Pointwise evaluation of `Iso.orProdAssoc`. -/
@[simp] theorem Iso.orProdAssoc_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (I : SimpleGraph U) (p : (V × W) × U) :
    Iso.orProdAssoc G H I p = (p.1.1, (p.1.2, p.2)) := rfl

/-- Inverse pointwise evaluation of `Iso.orProdAssoc`. -/
@[simp] theorem Iso.orProdAssoc_symm_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (I : SimpleGraph U) (p : V × (W × U)) :
    (Iso.orProdAssoc G H I).symm p = ((p.1, p.2.1), p.2.2) := rfl

/-- Congruence isomorphism for the OR product. -/
def Iso.orProdCongr {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e₁ : G ≃g G') (e₂ : H ≃g H') :
    G.orProd H ≃g G'.orProd H' where
  __ := e₁.toEquiv.prodCongr e₂.toEquiv
  map_rel_iff' {x y} := by
    simp [orProd_adj, e₁.map_rel_iff, e₂.map_rel_iff]

/-- Pointwise evaluation of `Iso.orProdCongr`. -/
@[simp] theorem Iso.orProdCongr_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e₁ : G ≃g G') (e₂ : H ≃g H') (p : V × W) :
    Iso.orProdCongr e₁ e₂ p = (e₁ p.1, e₂ p.2) := rfl

/-- Inverse pointwise evaluation of `Iso.orProdCongr`. -/
@[simp] theorem Iso.orProdCongr_symm_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e₁ : G ≃g G') (e₂ : H ≃g H') (p : V' × W') :
    (Iso.orProdCongr e₁ e₂).symm p = (e₁.symm p.1, e₂.symm p.2) := rfl

/-- Congruence and index-reindexing isomorphism for `SimpleGraph.piOrProd`. -/
def Iso.piOrProdCongr {ι₁ ι₂ : Type*} {W₁ : ι₁ → Type*}
    {W₂ : ι₂ → Type*} {G₁ : ∀ i, SimpleGraph (W₁ i)} {G₂ : ∀ j, SimpleGraph (W₂ j)}
    (e : ι₁ ≃ ι₂) (φ : ∀ i, G₁ i ≃g G₂ (e i)) : piOrProd G₁ ≃g piOrProd G₂ where
  __ := Equiv.piCongr e (fun i ↦ (φ i).toEquiv)
  map_rel_iff' {x y} := by
    simp only [piOrProd_adj]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply] at hj
      exact ⟨i, (φ i).map_rel_iff.mp hj⟩
    · rintro ⟨i, hi⟩
      refine ⟨e i, ?_⟩
      rw [Equiv.piCongr_apply_apply, Equiv.piCongr_apply_apply]
      exact (φ i).map_rel_iff.mpr hi

/-- Pointwise evaluation of `Iso.piOrProdCongr` at `e i`. -/
@[simp] theorem Iso.piOrProdCongr_apply_apply {ι₁ ι₂ : Type*} {W₁ : ι₁ → Type*}
    {W₂ : ι₂ → Type*} {G₁ : ∀ i, SimpleGraph (W₁ i)} {G₂ : ∀ j, SimpleGraph (W₂ j)}
    (e : ι₁ ≃ ι₂) (φ : ∀ i, G₁ i ≃g G₂ (e i)) (x : ∀ i, W₁ i) (i : ι₁) :
    Iso.piOrProdCongr e φ x (e i) = φ i (x i) :=
  Equiv.piCongr_apply_apply e (fun j ↦ (φ j).toEquiv) x i

/-- Inverse pointwise evaluation of `Iso.piOrProdCongr`. -/
@[simp] theorem Iso.piOrProdCongr_symm_apply {ι₁ ι₂ : Type*} {W₁ : ι₁ → Type*}
    {W₂ : ι₂ → Type*} {G₁ : ∀ i, SimpleGraph (W₁ i)} {G₂ : ∀ j, SimpleGraph (W₂ j)}
    (e : ι₁ ≃ ι₂) (φ : ∀ i, G₁ i ≃g G₂ (e i)) (y : ∀ j, W₂ j) (i : ι₁) :
    (Iso.piOrProdCongr e φ).symm y i = (φ i).symm (y (e i)) := rfl

/-- Sigma-currying isomorphism for `SimpleGraph.piOrProd`:
$\bigvee_{(i,j)} G_{i,j} \simeq_g \bigvee_i \bigvee_j G_{i,j}$. -/
def Iso.piOrProdSigma {ι : Type*} {κ : ι → Type*}
    {W : (i : ι) → κ i → Type*} (G : ∀ i j, SimpleGraph (W i j)) :
    piOrProd (fun p : Σ i, κ i ↦ G p.1 p.2) ≃g piOrProd (fun i ↦ piOrProd (G i)) where
  __ := Equiv.piCurry W
  map_rel_iff' {x y} := by
    simp only [piOrProd_adj, Equiv.piCurry_apply]
    exact ⟨fun ⟨i, j, hij⟩ ↦ ⟨⟨i, j⟩, hij⟩, fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨i, j, hij⟩⟩

/-- Pointwise evaluation of `Iso.piOrProdSigma`. -/
@[simp] theorem Iso.piOrProdSigma_apply {ι : Type*} {κ : ι → Type*}
    {W : (i : ι) → κ i → Type*} (G : ∀ i j, SimpleGraph (W i j))
    (x : ∀ p : Σ i, κ i, W p.1 p.2) (i : ι) (j : κ i) :
    Iso.piOrProdSigma G x i j = x ⟨i, j⟩ := rfl

/-- Inverse pointwise evaluation of `Iso.piOrProdSigma`. -/
@[simp] theorem Iso.piOrProdSigma_symm_apply {ι : Type*} {κ : ι → Type*}
    {W : (i : ι) → κ i → Type*} (G : ∀ i j, SimpleGraph (W i j))
    (y : ∀ i j, W i j) (p : Σ i, κ i) :
    (Iso.piOrProdSigma G).symm y p = y p.1 p.2 := by cases p; rfl

/-- Canonical isomorphism $G^{\vee 1} \simeq_g G$ evaluating at `0 : Fin 1`. -/
def Iso.orPowOne (G : SimpleGraph V) : G.orPow 1 ≃g G where
  toFun u := u 0
  invFun v _ := v
  left_inv u := funext fun i ↦ by rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, orPow_adj]
    exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨i, hi⟩ ↦ by rwa [Fin.eq_zero i] at hi⟩

/-- Pointwise evaluation of `Iso.orPowOne`. -/
@[simp] theorem Iso.orPowOne_apply (G : SimpleGraph V) (u : Fin 1 → V) :
    Iso.orPowOne G u = u 0 := rfl

/-- Inverse pointwise evaluation of `Iso.orPowOne`. -/
@[simp] theorem Iso.orPowOne_symm_apply (G : SimpleGraph V) (v : V) (i : Fin 1) :
    (Iso.orPowOne G).symm v i = v := rfl

/-- Canonical isomorphism $G^{\vee (m + n)} \simeq_g G^{\vee m} \vee G^{\vee n}$. -/
def Iso.orPowAdd (G : SimpleGraph V) (m n : ℕ) :
    G.orPow (m + n) ≃g (G.orPow m).orProd (G.orPow n) where
  toFun u := (fun i ↦ u (Fin.castAdd n i), fun j ↦ u (Fin.natAdd m j))
  invFun p := Fin.addCases p.1 p.2
  left_inv u := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  right_inv p := by ext i <;> simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, orProd_adj, orPow_adj]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · exact ⟨Fin.castAdd n i, hi⟩
      · exact ⟨Fin.natAdd m j, hj⟩
    · rintro ⟨k, hk⟩
      exact Fin.addCases (fun i h ↦ Or.inl ⟨i, h⟩) (fun j h ↦ Or.inr ⟨j, h⟩) k hk

/-- Pointwise evaluation of `Iso.orPowAdd`. -/
@[simp] theorem Iso.orPowAdd_apply (G : SimpleGraph V) (m n : ℕ) (u : Fin (m + n) → V) :
    Iso.orPowAdd G m n u = (fun i ↦ u (Fin.castAdd n i), fun j ↦ u (Fin.natAdd m j)) := rfl

/-- Inverse pointwise evaluation of `Iso.orPowAdd`. -/
@[simp] theorem Iso.orPowAdd_symm_apply (G : SimpleGraph V) (m n : ℕ)
    (p : (Fin m → V) × (Fin n → V)) :
    (Iso.orPowAdd G m n).symm p = Fin.addCases p.1 p.2 := rfl

/-- Canonical isomorphism $G^{\vee (n + 1)} \simeq_g G \vee G^{\vee n}$. -/
def Iso.orPowSucc (G : SimpleGraph V) (n : ℕ) :
    G.orPow (n + 1) ≃g G.orProd (G.orPow n) where
  toFun u := (u 0, Fin.tail u)
  invFun p := Fin.cons p.1 p.2
  left_inv u := Fin.cons_self_tail u
  right_inv p := by ext <;> simp
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, orProd_adj, orPow_adj]
    constructor
    · rintro (h0 | ⟨j, hj⟩)
      · exact ⟨0, h0⟩
      · exact ⟨j.succ, hj⟩
    · rintro ⟨k, hk⟩
      exact Fin.cases (fun h ↦ Or.inl h) (fun j h ↦ Or.inr ⟨j, h⟩) k hk

/-- Pointwise evaluation of `Iso.orPowSucc`. -/
@[simp] theorem Iso.orPowSucc_apply (G : SimpleGraph V) (n : ℕ) (u : Fin (n + 1) → V) :
    Iso.orPowSucc G n u = (u 0, Fin.tail u) := rfl

/-- Inverse pointwise evaluation of `Iso.orPowSucc`. -/
@[simp] theorem Iso.orPowSucc_symm_apply (G : SimpleGraph V) (n : ℕ) (p : V × (Fin n → V)) :
    (Iso.orPowSucc G n).symm p = Fin.cons p.1 p.2 := rfl

/-- Congruence isomorphism $G^{\vee n} \simeq_g H^{\vee n}$ from `G ≃g H`. -/
def Iso.orPowCongr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (n : ℕ) : G.orPow n ≃g H.orPow n where
  __ := Equiv.piCongrRight fun _ ↦ e.toEquiv
  map_rel_iff' {u v} := by
    simp only [orPow_adj, Equiv.piCongrRight_apply, Pi.map_apply]
    exact exists_congr fun i ↦ e.map_rel_iff

/-- Pointwise evaluation of `Iso.orPowCongr`. -/
@[simp] theorem Iso.orPowCongr_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (n : ℕ) (u : Fin n → V) (i : Fin n) :
    Iso.orPowCongr e n u i = e (u i) := rfl

/-- Inverse pointwise evaluation of `Iso.orPowCongr`. -/
@[simp] theorem Iso.orPowCongr_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (n : ℕ) (v : Fin n → W) (i : Fin n) :
    (Iso.orPowCongr e n).symm v i = e.symm (v i) := rfl

end Isomorphisms

/-! ### 3. Colorings and Independent Sets of OR Products -/

section BinaryColoringAndIndep

variable {V W α β : Type*}

/-- Product coloring of `G.orProd H` from colorings of `G` and `H`. -/
def Coloring.orProd {G : SimpleGraph V} {H : SimpleGraph W}
    (c₁ : G.Coloring α) (c₂ : H.Coloring β) : (G.orProd H).Coloring (α × β) :=
  Coloring.mk (fun p ↦ (c₁ p.1, c₂ p.2)) fun {x y} hxy ↦ by
    intro heq
    rw [Prod.ext_iff] at heq
    rcases orProd_adj.mp hxy with hG | hH
    · exact c₁.valid hG heq.1
    · exact c₂.valid hH heq.2

/-- Pointwise evaluation of `Coloring.orProd`. -/
@[simp, grind =] theorem Coloring.orProd_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (c₁ : G.Coloring α) (c₂ : H.Coloring β) (p : V × W) :
    Coloring.orProd c₁ c₂ p = (c₁ p.1, c₂ p.2) := rfl

/-- A subset `S ⊆ V × W` is independent in `G.orProd H` iff both coordinate projections are
independent sets in `G` and `H`. -/
theorem isIndepSet_orProd_iff {G : SimpleGraph V} {H : SimpleGraph W} {S : Set (V × W)} :
    (G.orProd H).IsIndepSet S ↔ G.IsIndepSet (Prod.fst '' S) ∧ H.IsIndepSet (Prod.snd '' S) := by
  constructor
  · intro hS
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq hadj
      exact hS hp hq (fun h ↦ hpq (congrArg Prod.fst h)) (orProd_adj.mpr (Or.inl hadj))
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq hadj
      exact hS hp hq (fun h ↦ hpq (congrArg Prod.snd h)) (orProd_adj.mpr (Or.inr hadj))
  · rintro ⟨hG, hH⟩ p hp q hq _ hadj
    rcases orProd_adj.mp hadj with h1 | h2
    · exact hG ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ (G.ne_of_adj h1) h1
    · exact hH ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ (H.ne_of_adj h2) h2

/-- A Cartesian product `s ×ˢ t` of independent sets is independent in `G.orProd H`. -/
theorem isIndepSet_prod_orProd {G : SimpleGraph V} {H : SimpleGraph W}
    {s : Finset V} {t : Finset W} (hs : G.IsIndepSet (s : Set V)) (ht : H.IsIndepSet (t : Set W)) :
    (G.orProd H).IsIndepSet ((s ×ˢ t : Finset (V × W)) : Set (V × W)) := by
  rw [isIndepSet_orProd_iff]
  exact ⟨hs.mono (by rintro _ ⟨p, hp, rfl⟩; simp only [Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hp; exact hp.1),
    ht.mono (by rintro _ ⟨p, hp, rfl⟩; simp only [Finset.coe_product, Set.mem_prod,
      Finset.mem_coe] at hp; exact hp.2)⟩

/-- Multiplicativity of independence number under the binary OR product:
`(G.orProd H).indepNum = G.indepNum * H.indepNum`. -/
theorem indepNum_orProd [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.orProd H).indepNum = G.indepNum * H.indepNum := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS⟩ := (G.orProd H).exists_isNIndepSet_indepNum
    obtain ⟨hG, hH⟩ := isIndepSet_orProd_iff.mp hS.isIndepSet
    have hsub : S ⊆ (S.image Prod.fst) ×ˢ (S.image Prod.snd) := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    have hcard_le : S.card ≤ (S.image Prod.fst).card * (S.image Prod.snd).card := by
      simpa [Finset.card_product] using Finset.card_le_card hsub
    have hG' : G.IsIndepSet ((S.image Prod.fst : Finset V) : Set V) := by
      simpa using hG
    have hH' : H.IsIndepSet ((S.image Prod.snd : Finset W) : Set W) := by
      simpa using hH
    rw [← hS.card_eq]
    exact hcard_le.trans (Nat.mul_le_mul hG'.card_le_indepNum hH'.card_le_indepNum)
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    obtain ⟨t, ht⟩ := H.exists_isNIndepSet_indepNum
    have hprod := (isIndepSet_prod_orProd hs.isIndepSet ht.isIndepSet).card_le_indepNum
    simpa [Finset.card_product, hs.card_eq, ht.card_eq] using hprod

end BinaryColoringAndIndep

section IndexedColoring

variable {ι : Type*} {W : ι → Type*} {α : Type*}

/-- Indexed product coloring of `piOrProd G` from component colorings `c i : (G i).Coloring (γ i)`.
-/
def Coloring.piOrProd {G : ∀ i : ι, SimpleGraph (W i)} {γ : ι → Type*}
    (c : ∀ i, (G i).Coloring (γ i)) : (piOrProd G).Coloring (∀ i, γ i) :=
  Coloring.mk (fun x i ↦ c i (x i)) fun {x y} hxy ↦ by
    obtain ⟨i, hi⟩ := piOrProd_adj.mp hxy
    intro heq
    exact (c i).valid hi (congrFun heq i)

/-- Pointwise evaluation of `Coloring.piOrProd`. -/
@[simp, grind =] theorem Coloring.piOrProd_apply {G : ∀ i : ι, SimpleGraph (W i)} {γ : ι → Type*}
    (c : ∀ i, (G i).Coloring (γ i)) (x : ∀ i, W i) (i : ι) :
    Coloring.piOrProd c x i = c i (x i) := rfl

/-- Disjoint-union coloring of `disjointUnion G` from component colorings into a shared alphabet.
-/
def Coloring.disjointUnion {G : ∀ i : ι, SimpleGraph (W i)}
    (c : ∀ i, (G i).Coloring α) : (disjointUnion G).Coloring α :=
  Coloring.mk (fun p ↦ c p.1 p.2) fun {x y} hxy ↦ by
    rcases x with ⟨i, u⟩
    rcases y with ⟨j, v⟩
    obtain ⟨h, hadj⟩ := (disjointUnion_adj G ⟨i, u⟩ ⟨j, v⟩).mp hxy
    dsimp only at h hadj
    subst h
    exact (c i).valid hadj

/-- Pointwise evaluation of `Coloring.disjointUnion`. -/
@[simp, grind =] theorem Coloring.disjointUnion_apply {G : ∀ i : ι, SimpleGraph (W i)}
    (c : ∀ i, (G i).Coloring α) (p : Σ i, W i) :
    Coloring.disjointUnion c p = c p.1 p.2 := rfl

/-- A Cartesian box `{x | ∀ i, x i ∈ s i}` of independent sets is independent in `piOrProd G`. -/
theorem isIndepSet_pi_piOrProd {G : ∀ i : ι, SimpleGraph (W i)} {s : ∀ i, Set (W i)}
    (hs : ∀ i, (G i).IsIndepSet (s i)) :
    (piOrProd G).IsIndepSet {x : ∀ i, W i | ∀ i, x i ∈ s i} := by
  intro x hx y hy _ hadj
  obtain ⟨i, hi⟩ := piOrProd_adj.mp hadj
  exact hs i (hx i) (hy i) ((G i).ne_of_adj hi) hi

end IndexedColoring

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- In `(cycleGraph 4).orProd (cycleGraph 4)`, `(0, 0)` and `(2, 2)` are non-adjacent whereas
`(0, 0)` and `(1, 0)` are adjacent. -/
theorem cycleGraph_four_orProd_witness :
    ¬ ((cycleGraph 4).orProd (cycleGraph 4)).Adj (0, 0) (2, 2) ∧
      ((cycleGraph 4).orProd (cycleGraph 4)).Adj (0, 0) (1, 0) := by
  decide

end Witnesses

end SimpleGraph
