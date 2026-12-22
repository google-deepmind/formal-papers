module

public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Congruence.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Quot
import Mathlib.Data.ZMod.Basic

/-!
# Congruences on Rees Matrix Semigroups and Preston's Theorem

Formalizes $\mathcal{H}$-class subgroup isomorphisms, sandwich-matrix extracts
$q_{\lambda\mu i j}$, linked equivalence triples, and Preston's Theorem (Preston 1961;
Howie 1995, §3.2 and Theorem 3.5.8) establishing a canonical bijection between congruences on a
Rees matrix semigroup $\mathcal{M}[G; I, \Lambda; P]$ (`Semigroup.ReesMatrix G I Λ P`) over a
group $G$ and linked equivalence triples $(N, S, T)$.

All declarations are proved under standard Lean axioms.

## References

* Callum Barber, Nik Ruškuc, *Comparing Numbers of Diagonal Subsemigroups and Congruences for
  Semigroups*, arXiv:2602.17286 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Semigroup

namespace ReesMatrix

/-! ### 1. $\mathcal{H}$-Class Subsemigroups and Group Isomorphisms -/

section HClass

variable {G I Λ : Type*}

/-- The $\mathcal{H}$-class $H_{i\lambda} = \{ (i, g, \lambda) \mid g \in G \}$ as a
subsemigroup of `ReesMatrix G I Λ P`. -/
def hClassSubsemigroup [Semigroup G] (P : Λ → I → G) (i : I) (l : Λ) :
    Subsemigroup (ReesMatrix G I Λ P) where
  carrier := {x | x.row = i ∧ x.col = l}
  mul_mem' ha hb := ⟨by simp [ha.1], by simp [hb.2]⟩

@[simp]
theorem mem_hClassSubsemigroup_iff [Semigroup G] {P : Λ → I → G} {i : I} {l : Λ}
    {x : ReesMatrix G I Λ P} :
    x ∈ hClassSubsemigroup P i l ↔ x.row = i ∧ x.col = l := by rfl

/-- Each $\mathcal{H}$-class $H_{i\lambda}$ of a Rees matrix semigroup over a group $G$ is
multiplicatively isomorphic to $G$ via $g \mapsto (i, g p_{\lambda i}^{-1}, \lambda)$. -/
def hClassMulEquiv [Group G] (P : Λ → I → G) (i : I) (l : Λ) :
    G ≃* hClassSubsemigroup P i l where
  toFun g := ⟨⟨i, g * (P l i)⁻¹, l⟩, rfl, rfl⟩
  invFun x := x.val.val * P l i
  left_inv g := by simp
  right_inv x := by ext <;> simp [x.property.1.symm, x.property.2.symm]
  map_mul' g h := by ext <;> simp [mul_assoc]

@[simp]
theorem hClassMulEquiv_apply [Group G] (P : Λ → I → G) (i : I) (l : Λ) (g : G) :
    hClassMulEquiv P i l g =
      ⟨⟨i, g * (P l i)⁻¹, l⟩, mem_hClassSubsemigroup_iff.mpr ⟨rfl, rfl⟩⟩ := by rfl

@[simp]
theorem hClassMulEquiv_symm_apply [Group G] (P : Λ → I → G) (i : I) (l : Λ)
    (x : hClassSubsemigroup P i l) :
    (hClassMulEquiv P i l).symm x = x.val.val * P l i := by rfl

end HClass

/-! ### 2. Sandwich-Matrix Extracts -/

section Extract

variable {G I Λ : Type*} [Group G]

/-- The sandwich-matrix extract $q_{\lambda\mu i j} = p_{\lambda i} p_{\mu i}^{-1}
p_{\mu j} p_{\lambda j}^{-1}$ associated to rows $i, j \in I$ and columns
$\lambda, \mu \in \Lambda$. -/
def extract (P : Λ → I → G) (l m : Λ) (i j : I) : G :=
  P l i * (P m i)⁻¹ * P m j * (P l j)⁻¹

/-- Definitional expansion of `extract`. -/
theorem extract_def (P : Λ → I → G) (l m : Λ) (i j : I) :
    extract P l m i j = P l i * (P m i)⁻¹ * P m j * (P l j)⁻¹ := by rfl

@[simp]
theorem extract_self_row (P : Λ → I → G) (l m : Λ) (i : I) : extract P l m i i = 1 := by
  simp [extract_def, mul_assoc]

@[simp]
theorem extract_self_col (P : Λ → I → G) (l : Λ) (i j : I) : extract P l l i j = 1 := by
  simp [extract_def]

/-- Inverting an extract swaps its row indices. -/
theorem extract_inv (P : Λ → I → G) (l m : Λ) (i j : I) :
    (extract P l m i j)⁻¹ = extract P l m j i := by
  simp [extract_def, mul_assoc]

/-- Conjugating $q_{\lambda\mu i j}$ by $p_{\mu i} p_{\lambda i}^{-1}$ yields
$q_{\mu\lambda j i}$. -/
theorem extract_conj_swap (P : Λ → I → G) (l m : Λ) (i j : I) :
    P m i * (P l i)⁻¹ * extract P l m i j * (P m i * (P l i)⁻¹)⁻¹ = extract P m l j i := by
  simp [extract_def, mul_assoc]

/-- Multiplicative cocycle law along rows:
$q_{\lambda\mu i j} q_{\lambda\mu j k} = q_{\lambda\mu i k}$. -/
theorem extract_mul_row (P : Λ → I → G) (l m : Λ) (i j k : I) :
    extract P l m i j * extract P l m j k = extract P l m i k := by
  simp [extract_def, mul_assoc]

/-- Membership of an extract in a normal subgroup is invariant under swapping row indices,
column indices, or both. -/
theorem extract_mem_normal_symm {P : Λ → I → G} {N : Subgroup G} [hN : N.Normal]
    {l m : Λ} {i j : I} (h : extract P l m i j ∈ N) :
    extract P m l i j ∈ N ∧ extract P m l j i ∈ N ∧ extract P l m j i ∈ N := by
  have hji : extract P l m j i ∈ N := by rw [← extract_inv]; exact N.inv_mem h
  have hswap : extract P m l j i ∈ N := by rw [← extract_conj_swap]; exact hN.conj_mem _ h _
  have hml : extract P m l i j ∈ N := by rw [← extract_inv]; exact N.inv_mem hswap
  exact ⟨hml, hswap, hji⟩

/-- Transitivity of extract membership in a normal subgroup along columns. -/
theorem extract_mem_normal_mul_col {P : Λ → I → G} {N : Subgroup G} [hN : N.Normal]
    {l m ν : Λ} {i j : I} (h₁ : extract P l m i j ∈ N) (h₂ : extract P m ν i j ∈ N) :
    extract P l ν i j ∈ N := by
  have hc₁ : (P l i)⁻¹ * extract P l m i j * ((P l i)⁻¹)⁻¹ ∈ N := hN.conj_mem _ h₁ _
  have hc₂ : (P m i)⁻¹ * extract P m ν i j * ((P m i)⁻¹)⁻¹ ∈ N := hN.conj_mem _ h₂ _
  have hconj := hN.conj_mem _ (N.mul_mem hc₂ hc₁) (P l i)
  convert hconj using 1
  simp [extract_def, mul_assoc]

/-- Chain transitivity of extract membership in a subgroup along a finite row path. -/
theorem extract_mem_normal_chain_row (P : Λ → I → G) {N : Subgroup G}
    (l m : Λ) (f : ℕ → I) (n : ℕ)
    (h : ∀ k < n, extract P l m (f k) (f (k + 1)) ∈ N) :
    extract P l m (f 0) (f n) ∈ N := by
  induction n with
  | zero => rw [extract_self_row]; exact N.one_mem
  | succ n ih =>
    rw [← extract_mul_row P l m (f 0) (f n) (f (n + 1))]
    exact N.mul_mem (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

/-- Chain transitivity of extract membership in a normal subgroup along a finite column path. -/
theorem extract_mem_normal_chain_col (P : Λ → I → G) {N : Subgroup G} [N.Normal]
    (i j : I) (f : ℕ → Λ) (n : ℕ)
    (h : ∀ k < n, extract P (f k) (f (k + 1)) i j ∈ N) :
    extract P (f 0) (f n) i j ∈ N := by
  induction n with
  | zero => rw [extract_self_col]; exact N.one_mem
  | succ n ih =>
    exact extract_mem_normal_mul_col
      (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) (h n (Nat.lt_succ_self n))

end Extract

/-! ### 3. Linked Triples and Relation Constructions -/

section LinkedAndRelations

variable {G I Λ : Type*} [Group G]

/-- A triple `(N, S, T)` is linked with respect to the sandwich matrix `P` when every
`S`-related row pair and every `T`-related column pair produces extracts in `N`. -/
def IsLinked (P : Λ → I → G) (N : Subgroup G) (S : I → I → Prop) (T : Λ → Λ → Prop) : Prop :=
  (∀ i j l m, S i j → extract P l m i j ∈ N) ∧ (∀ i j l m, T l m → extract P l m i j ∈ N)

/-- Definitional expansion of `IsLinked`. -/
theorem isLinked_def (P : Λ → I → G) (N : Subgroup G) (S : I → I → Prop) (T : Λ → Λ → Prop) :
    IsLinked P N S T =
      ((∀ i j l m, S i j → extract P l m i j ∈ N) ∧
        (∀ i j l m, T l m → extract P l m i j ∈ N)) := by rfl

@[simp]
theorem isLinked_iff (P : Λ → I → G) (N : Subgroup G) (S : I → I → Prop) (T : Λ → Λ → Prop) :
    IsLinked P N S T ↔
      (∀ i j l m, S i j → extract P l m i j ∈ N) ∧
        (∀ i j l m, T l m → extract P l m i j ∈ N) := by rfl

/-- The subset of `G` consisting of elements `g` related to `1` in every $\mathcal{H}$-class
by a binary relation `ρ` on `ReesMatrix G I Λ P`. -/
def normalSetOfRel (P : Λ → I → G) (ρ : ReesMatrix G I Λ P → ReesMatrix G I Λ P → Prop) : Set G :=
  {g | ∀ i l, ρ ⟨i, g, l⟩ ⟨i, 1, l⟩}

/-- Definitional expansion of `normalSetOfRel`. -/
theorem normalSetOfRel_def (P : Λ → I → G)
    (ρ : ReesMatrix G I Λ P → ReesMatrix G I Λ P → Prop) :
    normalSetOfRel P ρ = {g | ∀ i l, ρ ⟨i, g, l⟩ ⟨i, 1, l⟩} := by rfl

@[simp]
theorem mem_normalSetOfRel_iff (P : Λ → I → G)
    (ρ : ReesMatrix G I Λ P → ReesMatrix G I Λ P → Prop) (g : G) :
    g ∈ normalSetOfRel P ρ ↔ ∀ i l, ρ ⟨i, g, l⟩ ⟨i, 1, l⟩ := by rfl

/-- The induced row relation on `I` comparing idempotents in the same column under `ρ`. -/
def rowRelOfRel (P : Λ → I → G) (ρ : ReesMatrix G I Λ P → ReesMatrix G I Λ P → Prop)
    (i j : I) : Prop :=
  ∀ l, ρ ⟨i, (P l i)⁻¹, l⟩ ⟨j, (P l j)⁻¹, l⟩

/-- Definitional expansion of `rowRelOfRel`. -/
theorem rowRelOfRel_def (P : Λ → I → G)
    (ρ : ReesMatrix G I Λ P → ReesMatrix G I Λ P → Prop) :
    rowRelOfRel P ρ = fun i j ↦ ∀ l, ρ ⟨i, (P l i)⁻¹, l⟩ ⟨j, (P l j)⁻¹, l⟩ := by rfl

@[simp]
theorem rowRelOfRel_iff (P : Λ → I → G)
    (ρ : ReesMatrix G I Λ P → ReesMatrix G I Λ P → Prop) (i j : I) :
    rowRelOfRel P ρ i j ↔ ∀ l, ρ ⟨i, (P l i)⁻¹, l⟩ ⟨j, (P l j)⁻¹, l⟩ := by rfl

/-- The induced column relation on `Λ` comparing idempotents in the same row under `ρ`. -/
def colRelOfRel (P : Λ → I → G) (ρ : ReesMatrix G I Λ P → ReesMatrix G I Λ P → Prop)
    (l m : Λ) : Prop :=
  ∀ i, ρ ⟨i, (P l i)⁻¹, l⟩ ⟨i, (P m i)⁻¹, m⟩

/-- Definitional expansion of `colRelOfRel`. -/
theorem colRelOfRel_def (P : Λ → I → G)
    (ρ : ReesMatrix G I Λ P → ReesMatrix G I Λ P → Prop) :
    colRelOfRel P ρ = fun l m ↦ ∀ i, ρ ⟨i, (P l i)⁻¹, l⟩ ⟨i, (P m i)⁻¹, m⟩ := by rfl

@[simp]
theorem colRelOfRel_iff (P : Λ → I → G)
    (ρ : ReesMatrix G I Λ P → ReesMatrix G I Λ P → Prop) (l m : Λ) :
    colRelOfRel P ρ l m ↔ ∀ i, ρ ⟨i, (P l i)⁻¹, l⟩ ⟨i, (P m i)⁻¹, m⟩ := by rfl

/-- The binary relation on `ReesMatrix G I Λ P` induced by a triple `(N, S, T)`. -/
def relOfTriple (P : Λ → I → G) (N : Subgroup G) (S : I → I → Prop) (T : Λ → Λ → Prop)
    (x y : ReesMatrix G I Λ P) : Prop :=
  S x.row y.row ∧ T x.col y.col ∧
    ∀ k ν, P ν x.row * x.val * P x.col k * (P y.col k)⁻¹ * y.val⁻¹ * (P ν y.row)⁻¹ ∈ N

/-- Definitional expansion of `relOfTriple`. -/
theorem relOfTriple_def (P : Λ → I → G) (N : Subgroup G) (S : I → I → Prop)
    (T : Λ → Λ → Prop) :
    relOfTriple P N S T = fun x y ↦
      S x.row y.row ∧ T x.col y.col ∧
        ∀ k ν,
          P ν x.row * x.val * P x.col k * (P y.col k)⁻¹ * y.val⁻¹ * (P ν y.row)⁻¹ ∈ N := by rfl

@[simp]
theorem relOfTriple_iff (P : Λ → I → G) (N : Subgroup G) (S : I → I → Prop)
    (T : Λ → Λ → Prop) (x y : ReesMatrix G I Λ P) :
    relOfTriple P N S T x y ↔
      S x.row y.row ∧ T x.col y.col ∧
        ∀ k ν,
          P ν x.row * x.val * P x.col k * (P y.col k)⁻¹ * y.val⁻¹ * (P ν y.row)⁻¹ ∈ N := by
  rfl

/-- Quotient-group reformulation of `relOfTriple` when `N` is normal in `G`. -/
theorem relOfTriple_iff_quotient {P : Λ → I → G} {N : Subgroup G} [N.Normal]
    {S : I → I → Prop} {T : Λ → Λ → Prop} (x y : ReesMatrix G I Λ P) :
    relOfTriple P N S T x y ↔
      S x.row y.row ∧ T x.col y.col ∧
        ∀ k ν, (↑(P ν x.row * x.val * P x.col k) : G ⧸ N) =
          ↑(P ν y.row * y.val * P y.col k) := by
  simp only [relOfTriple_iff, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv, mul_inv_rev,
    mul_assoc]

/-- Reflexivity of `relOfTriple` from reflexivity of `S` and `T`. -/
theorem relOfTriple_refl {P : Λ → I → G} {N : Subgroup G} {S : I → I → Prop}
    {T : Λ → Λ → Prop} (hS : ∀ i, S i i) (hT : ∀ l, T l l) (x : ReesMatrix G I Λ P) :
    relOfTriple P N S T x x := by
  refine ⟨hS x.row, hT x.col, fun k ν ↦ ?_⟩
  have h1 :
      P ν x.row * x.val * P x.col k * (P x.col k)⁻¹ * x.val⁻¹ * (P ν x.row)⁻¹ = 1 := by
    simp [mul_assoc]
  rw [h1]
  exact N.one_mem

/-- Compatibility of `relOfTriple` with Rees matrix multiplication when `N` is normal. -/
theorem relOfTriple_mul {P : Λ → I → G} {N : Subgroup G} [N.Normal]
    {S : I → I → Prop} {T : Λ → Λ → Prop} {x₁ y₁ x₂ y₂ : ReesMatrix G I Λ P}
    (h₁ : relOfTriple P N S T x₁ y₁) (h₂ : relOfTriple P N S T x₂ y₂) :
    relOfTriple P N S T (x₁ * x₂) (y₁ * y₂) := by
  rw [relOfTriple_iff_quotient] at h₁ h₂ ⊢
  refine ⟨h₁.1, h₂.2.1, fun k ν ↦ ?_⟩
  have hq₁ := h₁.2.2 x₂.row ν
  have hq₂ := h₂.2.2 k y₁.col
  change (↑(P ν x₁.row * (x₁.val * P x₁.col x₂.row * x₂.val) * P x₂.col k) : G ⧸ N) =
    ↑(P ν y₁.row * (y₁.val * P y₁.col y₂.row * y₂.val) * P y₂.col k)
  calc
    (↑(P ν x₁.row * (x₁.val * P x₁.col x₂.row * x₂.val) * P x₂.col k) : G ⧸ N)
        = ↑(P ν x₁.row * x₁.val * P x₁.col x₂.row) * ↑(x₂.val * P x₂.col k) := by
          simp [mul_assoc]
    _ = ↑(P ν y₁.row * y₁.val * P y₁.col x₂.row) * ↑(x₂.val * P x₂.col k) := by rw [hq₁]
    _ = ↑(P ν y₁.row * y₁.val) * ↑(P y₁.col x₂.row * x₂.val * P x₂.col k) := by
          simp [mul_assoc]
    _ = ↑(P ν y₁.row * y₁.val) * ↑(P y₁.col y₂.row * y₂.val * P y₂.col k) := by rw [hq₂]
    _ = ↑(P ν y₁.row * (y₁.val * P y₁.col y₂.row * y₂.val) * P y₂.col k) := by
          simp [mul_assoc]

/-- Symmetry of `relOfTriple` when `N` is normal and `S`, `T` are symmetric. -/
theorem relOfTriple_symm {P : Λ → I → G} {N : Subgroup G} [N.Normal]
    {S : I → I → Prop} {T : Λ → Λ → Prop}
    (hS : ∀ {i j}, S i j → S j i) (hT : ∀ {l m}, T l m → T m l)
    {x y : ReesMatrix G I Λ P} (h : relOfTriple P N S T x y) :
    relOfTriple P N S T y x := by
  rw [relOfTriple_iff_quotient] at h ⊢
  exact ⟨hS h.1, hT h.2.1, fun k ν ↦ (h.2.2 k ν).symm⟩

/-- Transitivity of `relOfTriple` when `N` is normal and `S`, `T` are transitive. -/
theorem relOfTriple_trans {P : Λ → I → G} {N : Subgroup G} [N.Normal]
    {S : I → I → Prop} {T : Λ → Λ → Prop}
    (hS : ∀ {i j k}, S i j → S j k → S i k)
    (hT : ∀ {l m ν}, T l m → T m ν → T l ν)
    {x y z : ReesMatrix G I Λ P}
    (hxy : relOfTriple P N S T x y) (hyz : relOfTriple P N S T y z) :
    relOfTriple P N S T x z := by
  rw [relOfTriple_iff_quotient] at hxy hyz ⊢
  exact ⟨hS hxy.1 hyz.1, hT hxy.2.1 hyz.2.1, fun k ν ↦ (hxy.2.2 k ν).trans (hyz.2.2 k ν)⟩

/-- Recovering the normal subgroup `N` from `relOfTriple P N S T`. -/
theorem normalSetOfRel_relOfTriple [Nonempty I] [Nonempty Λ] {P : Λ → I → G}
    {N : Subgroup G} [N.Normal] {S : I → I → Prop} {T : Λ → Λ → Prop}
    (hS : ∀ i, S i i) (hT : ∀ l, T l l) :
    normalSetOfRel P (relOfTriple P N S T) = (N : Set G) := by
  ext g
  simp only [mem_normalSetOfRel_iff, relOfTriple_iff_quotient, SetLike.mem_coe]
  constructor
  · intro hg
    obtain ⟨i⟩ := ‹Nonempty I›; obtain ⟨l⟩ := ‹Nonempty Λ›
    have hq := (hg i l).2.2 i l
    have h1 :
        (↑(P l i) : G ⧸ N) * (↑g : G ⧸ N) * ↑(P l i) =
          (↑(P l i) : G ⧸ N) * 1 * ↑(P l i) := by
      simpa [QuotientGroup.mk_mul, mul_assoc] using hq
    exact (QuotientGroup.eq_one_iff g).mp (mul_left_cancel (mul_right_cancel h1))
  · intro hg i l
    refine ⟨hS i, hT l, fun k ν ↦ ?_⟩
    have hq : (↑g : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    simp [QuotientGroup.mk_mul, hq]

/-- Recovering the row relation `S` from `relOfTriple P N S T` for a linked triple. -/
theorem rowRelOfRel_relOfTriple [Nonempty Λ] {P : Λ → I → G} {N : Subgroup G} [N.Normal]
    {S : I → I → Prop} {T : Λ → Λ → Prop} (hT : ∀ l, T l l) (hL : IsLinked P N S T) :
    rowRelOfRel P (relOfTriple P N S T) = S := by
  funext i j; apply propext
  simp only [rowRelOfRel_iff, relOfTriple_iff_quotient]
  constructor
  · intro h; obtain ⟨l⟩ := ‹Nonempty Λ›; exact (h l).1
  · intro hS l
    refine ⟨hS, hT l, fun k ν ↦ ?_⟩
    have hq : (↑(P ν i * (P l i)⁻¹) : G ⧸ N) = ↑(P ν j * (P l j)⁻¹) := by
      rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv, mul_inv_rev, inv_inv]
      simpa [extract_def, mul_assoc] using hL.1 i j ν l hS
    simpa [QuotientGroup.mk_mul] using congrArg (· * (↑(P l k) : G ⧸ N)) hq

/-- Recovering the column relation `T` from `relOfTriple P N S T` for a linked triple. -/
theorem colRelOfRel_relOfTriple [Nonempty I] {P : Λ → I → G} {N : Subgroup G} [hN : N.Normal]
    {S : I → I → Prop} {T : Λ → Λ → Prop} (hS : ∀ i, S i i) (hL : IsLinked P N S T) :
    colRelOfRel P (relOfTriple P N S T) = T := by
  funext l m; apply propext
  simp only [colRelOfRel_iff, relOfTriple_iff_quotient]
  constructor
  · intro h; obtain ⟨i⟩ := ‹Nonempty I›; exact (h i).2.1
  · intro hT i
    refine ⟨hS i, hT, fun k ν ↦ ?_⟩
    have hconj := hN.conj_mem _ (hL.2 k i l m hT) (P l i)⁻¹
    have hq : (↑((P l i)⁻¹ * P l k) : G ⧸ N) = ↑((P m i)⁻¹ * P m k) := by
      rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv, mul_inv_rev, inv_inv]
      simpa [extract_def, mul_assoc] using hconj
    simpa [QuotientGroup.mk_mul, mul_assoc] using congrArg ((↑(P ν i) : G ⧸ N) * ·) hq

end LinkedAndRelations

/-! ### 4. Linked Equivalence Triples and Preston's Theorem -/

section Preston

variable {G I Λ : Type*} [Group G]

/-- A linked equivalence triple `(N, S, T)` for a Rees matrix semigroup
$\mathcal{M}[G; I, \Lambda; P]$: a normal subgroup `N` of `G` together with equivalence
relations `S` on `I` and `T` on `Λ` satisfying the linking condition `IsLinked P N S T`. -/
@[ext]
structure LinkedEquivTriple (P : Λ → I → G) where
  /-- The normal subgroup $N \trianglelefteq G$. -/
  normal : Subgroup G
  /-- Proof that `normal` is normal in `G`. -/
  isNormal : normal.Normal
  /-- The row equivalence relation $S$ on $I$. -/
  rowRel : Setoid I
  /-- The column equivalence relation $T$ on $\Lambda$. -/
  colRel : Setoid Λ
  /-- Compatibility of `(normal, rowRel, colRel)` with the sandwich matrix `P`. -/
  linked : IsLinked P normal rowRel colRel

/-- The congruence on `ReesMatrix G I Λ P` induced by a linked equivalence triple. -/
def conOfLinkedEquivTriple (P : Λ → I → G) (t : LinkedEquivTriple P) :
    Con (ReesMatrix G I Λ P) where
  r := relOfTriple P t.normal t.rowRel t.colRel
  iseqv :=
    have := t.isNormal
    ⟨relOfTriple_refl t.rowRel.iseqv.refl t.colRel.iseqv.refl,
      relOfTriple_symm (fun h ↦ t.rowRel.iseqv.symm h) (fun h ↦ t.colRel.iseqv.symm h),
      relOfTriple_trans (S := t.rowRel) (T := t.colRel)
        (fun h₁ h₂ ↦ t.rowRel.iseqv.trans h₁ h₂) (fun h₁ h₂ ↦ t.colRel.iseqv.trans h₁ h₂)⟩
  mul' := have := t.isNormal; fun h₁ h₂ ↦ relOfTriple_mul h₁ h₂

@[simp]
theorem conOfLinkedEquivTriple_apply (P : Λ → I → G) (t : LinkedEquivTriple P)
    (x y : ReesMatrix G I Λ P) :
    conOfLinkedEquivTriple P t x y ↔ relOfTriple P t.normal t.rowRel t.colRel x y := by rfl

private theorem con_hClass_iff_div_mem_normalSet {P : Λ → I → G} (c : Con (ReesMatrix G I Λ P))
    (i : I) (l : Λ) (a b : G) :
    c ⟨i, a, l⟩ ⟨i, b, l⟩ ↔ a * b⁻¹ ∈ normalSetOfRel P c := by
  constructor
  · intro h i' l'
    have h1 := c.mul (c.refl (⟨i', (P l i)⁻¹, l⟩ : ReesMatrix G I Λ P)) h
    simpa [mul_assoc] using c.mul h1 (c.refl (⟨i, (P l i)⁻¹ * b⁻¹, l'⟩ : ReesMatrix G I Λ P))
  · intro h
    simpa [mul_assoc] using c.mul (h i l) (c.refl (⟨i, (P l i)⁻¹ * b, l⟩ : ReesMatrix G I Λ P))

private def normalSubgroupOfCon (P : Λ → I → G) (c : Con (ReesMatrix G I Λ P)) : Subgroup G where
  carrier := normalSetOfRel P c
  one_mem' _ _ := c.refl _
  mul_mem' {g h} hg hh i l := by
    have h1' : c ⟨i, g * h, l⟩ ⟨i, h, l⟩ := by
      simpa [mul_assoc] using
        c.mul (hg i l) (c.refl (⟨i, (P l i)⁻¹ * h, l⟩ : ReesMatrix G I Λ P))
    exact c.trans h1' (hh i l)
  inv_mem' {g} hg i l := by
    have h1' : c ⟨i, 1, l⟩ ⟨i, g⁻¹, l⟩ := by
      simpa [mul_assoc] using
        c.mul (hg i l) (c.refl (⟨i, (P l i)⁻¹ * g⁻¹, l⟩ : ReesMatrix G I Λ P))
    exact c.symm h1'

private theorem normalSubgroupOfCon_normal (P : Λ → I → G) (c : Con (ReesMatrix G I Λ P)) :
    (normalSubgroupOfCon P c).Normal where
  conj_mem g hg x i l := by
    have h1 := c.mul (c.refl (⟨i, x * (P l i)⁻¹, l⟩ : ReesMatrix G I Λ P)) (hg i l)
    simpa [mul_assoc] using c.mul h1 (c.refl (⟨i, (P l i)⁻¹ * x⁻¹, l⟩ : ReesMatrix G I Λ P))

private theorem con_sandwich_mem_normalSubgroupOfCon {P : Λ → I → G}
    (c : Con (ReesMatrix G I Λ P)) {x y : ReesMatrix G I Λ P} (h : c x y) (k : I) (ν : Λ) :
    P ν x.row * x.val * P x.col k * (P y.col k)⁻¹ * y.val⁻¹ * (P ν y.row)⁻¹ ∈
      normalSubgroupOfCon P c := by
  rcases x with ⟨i, g, l⟩; rcases y with ⟨j, u, m⟩
  have h1 := c.mul (c.refl (⟨k, (1 : G), ν⟩ : ReesMatrix G I Λ P)) h
  have h3 : c ⟨k, P ν i * g * P l k, ν⟩ ⟨k, P ν j * u * P m k, ν⟩ := by
    simpa [mul_assoc] using c.mul h1 (c.refl (⟨k, (1 : G), ν⟩ : ReesMatrix G I Λ P))
  change P ν i * g * P l k * (P m k)⁻¹ * u⁻¹ * (P ν j)⁻¹ ∈ normalSetOfRel P c
  simpa [mul_inv_rev, mul_assoc] using (con_hClass_iff_div_mem_normalSet c k ν _ _).mp h3

private theorem rowSetoidOfCon_iseqv (P : Λ → I → G) (c : Con (ReesMatrix G I Λ P)) :
    Equivalence (rowRelOfRel P c) :=
  ⟨fun _ _ ↦ c.refl _, fun h l ↦ c.symm (h l), fun h₁ h₂ l ↦ c.trans (h₁ l) (h₂ l)⟩

private theorem colSetoidOfCon_iseqv (P : Λ → I → G) (c : Con (ReesMatrix G I Λ P)) :
    Equivalence (colRelOfRel P c) :=
  ⟨fun _ _ ↦ c.refl _, fun h i ↦ c.symm (h i), fun h₁ h₂ i ↦ c.trans (h₁ i) (h₂ i)⟩

/-- The linked equivalence triple extracted from a congruence `c` on `ReesMatrix G I Λ P`. -/
def linkedEquivTripleOfCon (P : Λ → I → G) (c : Con (ReesMatrix G I Λ P)) :
    LinkedEquivTriple P where
  normal := normalSubgroupOfCon P c
  isNormal := normalSubgroupOfCon_normal P c
  rowRel := ⟨rowRelOfRel P c, rowSetoidOfCon_iseqv P c⟩
  colRel := ⟨colRelOfRel P c, colSetoidOfCon_iseqv P c⟩
  linked := by
    constructor
    · intro i j l m hS
      simpa [extract_def, mul_assoc] using con_sandwich_mem_normalSubgroupOfCon c (hS m) j l
    · intro i j l m hT
      have hji : extract P l m j i ∈ normalSubgroupOfCon P c := by
        simpa [extract_def, mul_assoc] using con_sandwich_mem_normalSubgroupOfCon c (hT i) j l
      rw [← extract_inv]
      exact (normalSubgroupOfCon P c).inv_mem hji

@[simp]
theorem linkedEquivTripleOfCon_normal_coe (P : Λ → I → G) (c : Con (ReesMatrix G I Λ P)) :
    ((linkedEquivTripleOfCon P c).normal : Set G) = normalSetOfRel P c := by rfl

@[simp]
theorem mem_linkedEquivTripleOfCon_normal_iff (P : Λ → I → G) (c : Con (ReesMatrix G I Λ P))
    (g : G) :
    g ∈ (linkedEquivTripleOfCon P c).normal ↔ ∀ i l, c ⟨i, g, l⟩ ⟨i, 1, l⟩ := by rfl

@[simp]
theorem linkedEquivTripleOfCon_rowRel_r (P : Λ → I → G) (c : Con (ReesMatrix G I Λ P)) :
    ⇑(linkedEquivTripleOfCon P c).rowRel = rowRelOfRel P c := by rfl

@[simp]
theorem linkedEquivTripleOfCon_colRel_r (P : Λ → I → G) (c : Con (ReesMatrix G I Λ P)) :
    ⇑(linkedEquivTripleOfCon P c).colRel = colRelOfRel P c := by rfl

/-- Characterization of a congruence on `ReesMatrix G I Λ P` in terms of its associated linked
equivalence triple. -/
theorem con_iff_relOfTriple (P : Λ → I → G) (c : Con (ReesMatrix G I Λ P))
    (x y : ReesMatrix G I Λ P) :
    c x y ↔
      relOfTriple P (linkedEquivTripleOfCon P c).normal
        (linkedEquivTripleOfCon P c).rowRel
        (linkedEquivTripleOfCon P c).colRel x y := by
  have hN : (normalSubgroupOfCon P c).Normal := normalSubgroupOfCon_normal P c
  rcases x with ⟨i, g, l⟩; rcases y with ⟨j, h, m⟩
  constructor
  · intro hxy
    have hsand := fun k ν ↦ con_sandwich_mem_normalSubgroupOfCon c hxy k ν
    refine ⟨fun l' ↦ ?_, fun r ↦ ?_, hsand⟩
    · have hr' :
          c ⟨i, (P l' i)⁻¹, l'⟩ ⟨j, h * P m i * (P l i)⁻¹ * g⁻¹ * (P l' i)⁻¹, l'⟩ := by
        simpa [mul_assoc] using
          c.mul hxy (c.refl (⟨i, (P l i)⁻¹ * g⁻¹ * (P l' i)⁻¹, l'⟩ : ReesMatrix G I Λ P))
      have ha_inv := (normalSubgroupOfCon P c).inv_mem (hsand i l')
      have hdiv :
          (h * P m i * (P l i)⁻¹ * g⁻¹ * (P l' i)⁻¹) * ((P l' j)⁻¹)⁻¹ ∈
            normalSetOfRel P c := by
        change _ ∈ normalSubgroupOfCon P c
        simpa [mul_inv_rev, mul_assoc] using hN.conj_mem _ ha_inv (P l' j)⁻¹
      exact c.trans hr' ((con_hClass_iff_div_mem_normalSet c j l' _ _).mpr hdiv)
    · have hl' :
          c ⟨r, (P l r)⁻¹, l⟩ ⟨r, (P l r)⁻¹ * g⁻¹ * (P l i)⁻¹ * P l j * h, m⟩ := by
        simpa [mul_assoc] using
          c.mul (c.refl (⟨r, (P l r)⁻¹ * g⁻¹ * (P l i)⁻¹, l⟩ : ReesMatrix G I Λ P)) hxy
      have hb_inv := (normalSubgroupOfCon P c).inv_mem (hsand r l)
      have hdiv :
          ((P l r)⁻¹ * g⁻¹ * (P l i)⁻¹ * P l j * h) * ((P m r)⁻¹)⁻¹ ∈
            normalSetOfRel P c := by
        change _ ∈ normalSubgroupOfCon P c
        simpa [mul_inv_rev, mul_assoc] using hN.conj_mem _ hb_inv ((P l r)⁻¹ * g⁻¹ * (P l i)⁻¹)
      exact c.trans hl' ((con_hClass_iff_div_mem_normalSet c r m _ _).mpr hdiv)
  · rintro ⟨hS, hT, hsand⟩
    have h1' : c ⟨i, g, l⟩ ⟨j, (P l j)⁻¹ * P l i * g, l⟩ := by
      simpa [mul_assoc] using c.mul (hS l) (c.refl (⟨i, g, l⟩ : ReesMatrix G I Λ P))
    have h2' :
        c ⟨j, (P l j)⁻¹ * P l i * g, l⟩
          ⟨j, (P l j)⁻¹ * P l i * g * P l j * (P m j)⁻¹, m⟩ := by
      simpa [mul_assoc] using
        c.mul (c.refl (⟨j, (P l j)⁻¹ * P l i * g, l⟩ : ReesMatrix G I Λ P)) (hT j)
    have hdiv :
        ((P l j)⁻¹ * P l i * g * P l j * (P m j)⁻¹) * h⁻¹ ∈ normalSetOfRel P c := by
      change _ ∈ normalSubgroupOfCon P c
      simpa [mul_assoc] using hN.conj_mem _ (hsand j l) (P l j)⁻¹
    exact c.trans (c.trans h1' h2') ((con_hClass_iff_div_mem_normalSet c j m _ _).mpr hdiv)

/-- **Preston's Theorem** (Preston 1961; Howie 1995, Theorem 3.5.8): for nonempty index sets
$I$ and $\Lambda$, congruences on the Rees matrix semigroup $\mathcal{M}[G; I, \Lambda; P]$
are in canonical bijection with linked equivalence triples `(N, S, T)`. -/
def conEquivLinkedEquivTriple [Nonempty I] [Nonempty Λ] (P : Λ → I → G) :
    Con (ReesMatrix G I Λ P) ≃ LinkedEquivTriple P where
  toFun := linkedEquivTripleOfCon P
  invFun := conOfLinkedEquivTriple P
  left_inv c := by
    ext x y; rw [conOfLinkedEquivTriple_apply]; exact (con_iff_relOfTriple P c x y).symm
  right_inv t := by
    have := t.isNormal
    have hrel : ⇑(conOfLinkedEquivTriple P t) = relOfTriple P t.normal t.rowRel t.colRel := by
      funext x y; exact propext (conOfLinkedEquivTriple_apply P t x y)
    apply LinkedEquivTriple.ext
    · ext x
      simpa [hrel] using Set.ext_iff.mp
        (normalSetOfRel_relOfTriple (P := P) (N := t.normal)
          t.rowRel.iseqv.refl t.colRel.iseqv.refl) x
    · ext x y
      simpa [hrel] using congrFun (congrFun
        (rowRelOfRel_relOfTriple (P := P) (N := t.normal)
          t.colRel.iseqv.refl t.linked) x) y
    · ext x y
      simpa [hrel] using congrFun (congrFun
        (colRelOfRel_relOfTriple (P := P) (N := t.normal)
          t.rowRel.iseqv.refl t.linked) x) y

@[simp]
theorem conEquivLinkedEquivTriple_apply [Nonempty I] [Nonempty Λ] (P : Λ → I → G)
    (c : Con (ReesMatrix G I Λ P)) :
    conEquivLinkedEquivTriple P c = linkedEquivTripleOfCon P c := by rfl

@[simp]
theorem conEquivLinkedEquivTriple_symm_apply [Nonempty I] [Nonempty Λ] (P : Λ → I → G)
    (t : LinkedEquivTriple P) :
    (conEquivLinkedEquivTriple P).symm t = conOfLinkedEquivTriple P t := by rfl

end Preston

/-! ### 5. Concrete Non-Degenerate Witness -/

section ConcreteWitness

/-- A concrete $2 \times 2$ sandwich matrix over
$C_2 \cong \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ with entries
$P(0, 0) = P(0, 1) = P(1, 0) = 1$ and $P(1, 1) = a \ne 1$. -/
def exampleMatrix : Fin 2 → Fin 2 → Multiplicative (ZMod 2) :=
  fun l i ↦ if l = 1 ∧ i = 1 then Multiplicative.ofAdd (1 : ZMod 2) else 1

/-- The concrete sandwich matrix has a nontrivial extract $q_{0, 1, 0, 1} = a \ne 1$. -/
theorem exampleMatrix_extract_ne_one : extract exampleMatrix 0 1 0 1 ≠ 1 := by decide

/-- Linking is genuinely nontrivial on `exampleMatrix`: identifying the two rows while keeping
the trivial subgroup `⊥` fails the linking condition. -/
theorem exampleMatrix_not_isLinked_bot :
    ¬ IsLinked exampleMatrix ⊥ (fun _ _ ↦ True) (· = ·) := by
  intro hL
  exact exampleMatrix_extract_ne_one (Subgroup.mem_bot.mp (hL.1 0 1 0 1 trivial))

/-- A concrete linked equivalence triple on `exampleMatrix` with `normal = ⊤`, universal row
relation, and equality on columns. -/
def exampleLinkedEquivTriple : LinkedEquivTriple exampleMatrix where
  normal := ⊤
  isNormal := ⟨fun _ _ _ ↦ Subgroup.mem_top _⟩
  rowRel := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
  colRel := ⟨(· = ·), ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩⟩
  linked := ⟨fun _ _ _ _ _ ↦ Subgroup.mem_top _, fun _ _ _ _ _ ↦ Subgroup.mem_top _⟩

/-- The congruence induced by `exampleLinkedEquivTriple` is proper: it identifies distinct
elements with the same column, while separating elements in different columns. -/
theorem exampleCon_proper :
    let c := conOfLinkedEquivTriple exampleMatrix exampleLinkedEquivTriple
    c ⟨0, 1, 0⟩ ⟨1, 1, 0⟩ ∧ ¬ c ⟨0, 1, 0⟩ ⟨0, 1, 1⟩ := by
  dsimp only
  rw [conOfLinkedEquivTriple_apply, conOfLinkedEquivTriple_apply,
    relOfTriple_iff, relOfTriple_iff]
  refine ⟨⟨trivial, rfl, fun _ _ ↦ Subgroup.mem_top _⟩, fun h ↦ ?_⟩
  have hcol : (0 : Fin 2) = 1 := h.2.1
  exact absurd hcol (by decide)

/-- Round-trip verification of Preston's bijection on `exampleLinkedEquivTriple`. -/
theorem exampleCon_roundtrip :
    conEquivLinkedEquivTriple exampleMatrix
      (conOfLinkedEquivTriple exampleMatrix exampleLinkedEquivTriple) =
      exampleLinkedEquivTriple :=
  (conEquivLinkedEquivTriple exampleMatrix).apply_symm_apply exampleLinkedEquivTriple

end ConcreteWitness

end ReesMatrix

end Semigroup
