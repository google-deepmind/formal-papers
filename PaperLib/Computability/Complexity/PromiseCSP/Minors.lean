module

public import PaperLib.Computability.Complexity.PromiseCSP.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card

/-!
# Polymorphisms, Function Minors, Minor Chains, and Bounded-Size Selectors

Develops the universal-algebraic polymorphism and function-minor framework for single-relation
promise constraint satisfaction problems ($\mathrm{PCSP}(\mathcal{A}, \mathcal{B})$) strictly under
standard Lean axioms:

- Polymorphisms `IsPolymorphism 𝒜 ℬ f`, coordinate projections along homomorphisms, and minion
  pullback/pushforward (`IsPolymorphism.comp_hom`) along template relaxations `𝒜 → 𝒜'` and
  `ℬ' → ℬ`.
- Function minors `IsMinor f π g`, reflexivity and transitivity of minor maps, closure of
  `Pol(𝒜, ℬ)` under taking minors (`IsPolymorphism.minor`), and multi-step composition
  `composeMinorChain` along minor chains (`isMinor_composeMinorChain`).
- Bounded-size chain-of-minors selectors `HasChainMinorSelector 𝒜 ℬ k l` (Brandts–Wrochna–Živný
  2021), cardinality monotonicity, transfer along homomorphic relaxations
  (`HasChainMinorSelector.of_hom`), and unconditional impossibility whenever `ℬ` contains a
  reflexive constant tuple (`not_hasChainMinorSelector_of_const_tuple`).

## Main declarations

- **Polymorphisms & minors**: `Computability.IsPolymorphism`,
  `Computability.IsPolymorphism.proj_hom`, `Computability.IsPolymorphism.comp_hom`,
  `Computability.IsMinor`, `Computability.IsMinor.id`, `Computability.IsMinor.trans`,
  `Computability.IsMinor.comp_hom`, `Computability.IsPolymorphism.minor`.
- **Minor chains & selectors**: `Computability.PolyElem`, `Computability.PolyElem.mapHom`,
  `Computability.composeMinorChain`, `Computability.isMinor_composeMinorChain`,
  `Computability.HasChainMinorSelector`, `Computability.HasChainMinorSelector.mono_card`,
  `Computability.HasChainMinorSelector.of_hom`,
  `Computability.not_hasChainMinorSelector_zero_chain`,
  `Computability.not_hasChainMinorSelector_of_const_tuple`.

## References

* Tamio-Vesa Nakajima, Zephyr Verwimp, Marcin Wrochna, Stanislav Živný, *Complexity of
  approximate conflict-free, linearly-ordered, and nonmonochromatic hypergraph colourings*,
  arXiv:2501.12062 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Section 1: Polymorphisms and Function Minors -/

/-- An `n`-ary function `f : A^n → B` is a polymorphism of `(𝒜, ℬ)` if applying `f` row-wise
to any `r × n` matrix whose columns belong to `𝒜.rel` produces a tuple in `ℬ.rel`. -/
def IsPolymorphism {A B : Type*} {r n : ℕ} (𝒜 : RelStruct A r) (ℬ : RelStruct B r)
    (f : (Fin n → A) → B) : Prop :=
  ∀ M : Fin r → Fin n → A, (∀ j : Fin n, (fun i ↦ M i j) ∈ 𝒜.rel) → (fun i ↦ f (M i)) ∈ ℬ.rel

lemma isPolymorphism_def {A B : Type*} {r n : ℕ} (𝒜 : RelStruct A r) (ℬ : RelStruct B r)
    (f : (Fin n → A) → B) :
    IsPolymorphism 𝒜 ℬ f =
      (∀ M : Fin r → Fin n → A, (∀ j : Fin n, (fun i ↦ M i j) ∈ 𝒜.rel) →
        (fun i ↦ f (M i)) ∈ ℬ.rel) := by rfl

@[simp, grind =]
lemma isPolymorphism_iff {A B : Type*} {r n : ℕ} {𝒜 : RelStruct A r} {ℬ : RelStruct B r}
    {f : (Fin n → A) → B} :
    IsPolymorphism 𝒜 ℬ f ↔
      ∀ M : Fin r → Fin n → A, (∀ j : Fin n, (fun i ↦ M i j) ∈ 𝒜.rel) →
        (fun i ↦ f (M i)) ∈ ℬ.rel := Iff.rfl

/-- Composing any coordinate projection `x ↦ x j` with a relational homomorphism `h : 𝒜 → ℬ`
yields an `n`-ary dictatorship polymorphism of `(𝒜, ℬ)`. -/
theorem IsPolymorphism.proj_hom {A B : Type*} {r n : ℕ} {𝒜 : RelStruct A r} {ℬ : RelStruct B r}
    {h : A → B} (hh : IsRelHom 𝒜 ℬ h) (j : Fin n) :
    IsPolymorphism 𝒜 ℬ (fun x ↦ h (x j)) := by
  rw [isPolymorphism_iff]
  exact fun M hM ↦ isRelHom_iff.mp hh (fun i ↦ M i j) (hM j)

/-- Minion homomorphism induced by homomorphic relaxation (`g₁ : 𝒜 → 𝒜'` and `g₂ : ℬ' → ℬ`):
every polymorphism `f' ∈ Pol(𝒜', ℬ')` pulls back to `x ↦ g₂ (f' (g₁ ∘ x)) ∈ Pol(𝒜, ℬ)`. -/
theorem IsPolymorphism.comp_hom {A B A' B' : Type*} {r n : ℕ}
    {𝒜 : RelStruct A r} {ℬ : RelStruct B r}
    {𝒜' : RelStruct A' r} {ℬ' : RelStruct B' r}
    {g₁ : A → A'} {g₂ : B' → B} {f' : (Fin n → A') → B'}
    (hg₁ : IsRelHom 𝒜 𝒜' g₁) (hg₂ : IsRelHom ℬ' ℬ g₂) (hf' : IsPolymorphism 𝒜' ℬ' f') :
    IsPolymorphism 𝒜 ℬ (fun x ↦ g₂ (f' (fun j ↦ g₁ (x j)))) := by
  rw [isPolymorphism_iff] at hf' ⊢
  intro M hM
  exact isRelHom_iff.mp hg₂ _ (hf' (fun i j ↦ g₁ (M i j)) fun j ↦ isRelHom_iff.mp hg₁ _ (hM j))

/-- `g : A^m → B` is the minor of `f : A^n → B` given by `π : Fin n → Fin m` (`f →^π g`) if
`g(x_1, ..., x_m) = f(x_{π(1)}, ..., x_{π(n)})`. -/
def IsMinor {A B : Type*} {n m : ℕ} (f : (Fin n → A) → B) (π : Fin n → Fin m)
    (g : (Fin m → A) → B) : Prop :=
  ∀ x : Fin m → A, g x = f (fun i ↦ x (π i))

lemma isMinor_def {A B : Type*} {n m : ℕ} (f : (Fin n → A) → B) (π : Fin n → Fin m)
    (g : (Fin m → A) → B) :
    IsMinor f π g = ∀ x : Fin m → A, g x = f (fun i ↦ x (π i)) := by rfl

@[simp, grind =]
lemma isMinor_iff {A B : Type*} {n m : ℕ} {f : (Fin n → A) → B} {π : Fin n → Fin m}
    {g : (Fin m → A) → B} :
    IsMinor f π g ↔ ∀ x : Fin m → A, g x = f (fun i ↦ x (π i)) := Iff.rfl

/-- Reflexivity of `IsMinor` under the identity coordinate map. -/
theorem IsMinor.id {A B : Type*} {n : ℕ} (f : (Fin n → A) → B) :
    IsMinor f _root_.id f :=
  isMinor_iff.mpr fun _ ↦ rfl

/-- Transitivity of `IsMinor`: if `f →^π g` and `g →^σ h`, then `f →^(σ ∘ π) h`. -/
theorem IsMinor.trans {A B : Type*} {n m k : ℕ}
    {f : (Fin n → A) → B} {π : Fin n → Fin m} {g : (Fin m → A) → B}
    {σ : Fin m → Fin k} {h : (Fin k → A) → B}
    (hfg : IsMinor f π g) (hgh : IsMinor g σ h) :
    IsMinor f (σ ∘ π) h :=
  isMinor_iff.mpr fun x ↦ (isMinor_iff.mp hgh x).trans (isMinor_iff.mp hfg (fun j ↦ x (σ j)))

/-- Pre- and post-composition with maps `g₁ : A → A'` and `g₂ : B' → B` preserves `IsMinor`. -/
theorem IsMinor.comp_hom {A B A' B' : Type*} {n m : ℕ}
    (g₁ : A → A') (g₂ : B' → B)
    {f' : (Fin n → A') → B'} {π : Fin n → Fin m} {h' : (Fin m → A') → B'}
    (hπ : IsMinor f' π h') :
    IsMinor (fun x ↦ g₂ (f' (fun j ↦ g₁ (x j)))) π (fun y ↦ g₂ (h' (fun j ↦ g₁ (y j)))) :=
  isMinor_iff.mpr fun y ↦ congrArg g₂ (isMinor_iff.mp hπ (fun j ↦ g₁ (y j)))

/-- `Pol(𝒜, ℬ)` is closed under taking minors. -/
theorem IsPolymorphism.minor {A B : Type*} {r n m : ℕ} {𝒜 : RelStruct A r} {ℬ : RelStruct B r}
    {f : (Fin n → A) → B} {π : Fin n → Fin m} {g : (Fin m → A) → B}
    (hf : IsPolymorphism 𝒜 ℬ f) (hπ : IsMinor f π g) : IsPolymorphism 𝒜 ℬ g := by
  rw [isPolymorphism_iff] at hf ⊢
  intro M hM
  have hrow : (fun i ↦ g (M i)) = (fun i ↦ f (fun j ↦ M i (π j))) :=
    funext fun i ↦ isMinor_iff.mp hπ (M i)
  rw [hrow]
  exact hf (fun i j ↦ M i (π j)) fun j ↦ hM (π j)

/-! ### Section 2: Polymorphism Minion Elements, Minor Chains, and Selectors -/

/-- Element of the polymorphism minion `Pol(𝒜, ℬ)` of positive arity `arity ≥ 1`. -/
structure PolyElem {A B : Type*} {r : ℕ} (𝒜 : RelStruct A r) (ℬ : RelStruct B r) where
  /-- Arity of the polymorphism. -/
  arity : ℕ
  /-- Positivity of the arity. -/
  arity_pos : 1 ≤ arity
  /-- Underlying `arity`-ary function `A^arity → B`. -/
  fn : (Fin arity → A) → B
  /-- Proof that `fn` is a polymorphism of `(𝒜, ℬ)`. -/
  isPoly : IsPolymorphism 𝒜 ℬ fn

/-- Arity-preserving minion map `Pol(𝒜', ℬ') → Pol(𝒜, ℬ)` induced by `g₁ : 𝒜 → 𝒜'` and
`g₂ : ℬ' → ℬ`. -/
def PolyElem.mapHom {A B A' B' : Type*} {r : ℕ}
    {𝒜 : RelStruct A r} {ℬ : RelStruct B r}
    {𝒜' : RelStruct A' r} {ℬ' : RelStruct B' r}
    {g₁ : A → A'} {g₂ : B' → B}
    (hg₁ : IsRelHom 𝒜 𝒜' g₁) (hg₂ : IsRelHom ℬ' ℬ g₂)
    (f' : PolyElem 𝒜' ℬ') : PolyElem 𝒜 ℬ where
  arity := f'.arity
  arity_pos := f'.arity_pos
  fn x := g₂ (f'.fn (fun j ↦ g₁ (x j)))
  isPoly := f'.isPoly.comp_hom hg₁ hg₂

private def composeMinorAux {l : ℕ} {n : Fin (l + 1) → ℕ}
    (π : ∀ k : Fin l, Fin (n k.castSucc) → Fin (n k.succ))
    (i : ℕ) (hi : i < l + 1) : ∀ (j : ℕ) (hj : j < l + 1), i ≤ j →
      (Fin (n ⟨i, hi⟩) → Fin (n ⟨j, hj⟩))
  | 0, _, hij =>
    have hi0 : i = 0 := Nat.le_zero.mp hij
    fun x ↦ Fin.cast (by subst hi0; rfl) x
  | j + 1, _, hij =>
    if h : i = j + 1 then
      fun x ↦ Fin.cast (by subst h; rfl) x
    else
      fun x ↦ π ⟨j, by omega⟩ (composeMinorAux π i hi j (by omega) (by omega) x)

/-- Composition of minor maps `π_{i,j} : Fin (n i) → Fin (n j)` along an `l`-chain `i ≤ j`. -/
def composeMinorChain {l : ℕ} {n : Fin (l + 1) → ℕ}
    (π : ∀ k : Fin l, Fin (n k.castSucc) → Fin (n k.succ))
    {i j : Fin (l + 1)} (hij : i ≤ j) (x : Fin (n i)) : Fin (n j) :=
  composeMinorAux π i.val i.isLt j.val j.isLt hij x

@[simp]
lemma composeMinorChain_refl {l : ℕ} {n : Fin (l + 1) → ℕ}
    (π : ∀ k : Fin l, Fin (n k.castSucc) → Fin (n k.succ))
    (i : Fin (l + 1)) (x : Fin (n i)) :
    composeMinorChain π (le_refl i) x = x := by
  rcases i with ⟨i, hi⟩
  cases i with
  | zero => rfl
  | succ j => simp [composeMinorChain, composeMinorAux]

@[simp]
lemma composeMinorChain_step_right {l : ℕ} {n : Fin (l + 1) → ℕ}
    (π : ∀ k : Fin l, Fin (n k.castSucc) → Fin (n k.succ))
    {i : Fin (l + 1)} {k : Fin l} (hik : i ≤ k.castSucc) (x : Fin (n i)) :
    composeMinorChain π (hik.trans (le_of_lt k.castSucc_lt_succ)) x =
      π k (composeMinorChain π hik x) := by
  rcases i with ⟨i, hi⟩
  rcases k with ⟨j, hj⟩
  have hne : i ≠ j + 1 := by
    change i ≤ j at hik
    omega
  simp [composeMinorChain, composeMinorAux, hne]

private theorem isMinor_composeMinorAux {A B : Type*} {l : ℕ} {n : Fin (l + 1) → ℕ}
    {f : ∀ k : Fin (l + 1), (Fin (n k) → A) → B}
    {π : ∀ k : Fin l, Fin (n k.castSucc) → Fin (n k.succ)}
    (hπ : ∀ k : Fin l, IsMinor (f k.castSucc) (π k) (f k.succ))
    (i : ℕ) (hi : i < l + 1) : ∀ (j : ℕ) (hj : j < l + 1) (hij : i ≤ j),
      IsMinor (f ⟨i, hi⟩) (composeMinorAux π i hi j hj hij) (f ⟨j, hj⟩)
  | 0, _, hij => by
    rw [isMinor_iff]
    intro x
    have hi0 : i = 0 := Nat.le_zero.mp hij
    subst hi0
    simp [composeMinorAux]
  | j + 1, _, hij => by
    rw [isMinor_iff]
    intro x
    simp only [composeMinorAux]
    split_ifs with h
    · subst h; simp
    · exact (isMinor_iff.mp (hπ ⟨j, by omega⟩) x).trans
        (isMinor_iff.mp (isMinor_composeMinorAux hπ i hi j (by omega) (by omega))
          (fun a ↦ x (π ⟨j, by omega⟩ a)))

/-- Composition of minor relations along a chain `i ≤ j`. -/
theorem isMinor_composeMinorChain {A B : Type*} {l : ℕ} {n : Fin (l + 1) → ℕ}
    {f : ∀ k : Fin (l + 1), (Fin (n k) → A) → B}
    {π : ∀ k : Fin l, Fin (n k.castSucc) → Fin (n k.succ)}
    (hπ : ∀ k : Fin l, IsMinor (f k.castSucc) (π k) (f k.succ))
    {i j : Fin (l + 1)} (hij : i ≤ j) :
    IsMinor (f i) (composeMinorChain π hij) (f j) :=
  isMinor_composeMinorAux hπ i.val i.isLt j.val j.isLt hij

/-- Bounded-size selector condition on `Pol(𝒜, ℬ)` with chain bound `l` and size bound `k`:
there exists `sel` assigning to each `f ∈ Pol(𝒜, ℬ)` a subset `sel(f) ⊆ Fin f.arity` of
cardinality at most `k` such that every `l`-chain of minors `f_0 → ... → f_l` has `i < j` with
`π_{i,j}(sel(f_i)) ∩ sel(f_j) ≠ ∅`. -/
def HasChainMinorSelector {A B : Type*} {r : ℕ}
    (𝒜 : RelStruct A r) (ℬ : RelStruct B r) (k l : ℕ) : Prop :=
  ∃ sel : ∀ f : PolyElem 𝒜 ℬ, Finset (Fin f.arity),
    (∀ f, (sel f).card ≤ k) ∧
    ∀ (f : Fin (l + 1) → PolyElem 𝒜 ℬ)
      (π : ∀ i : Fin l, Fin (f i.castSucc).arity → Fin (f i.succ).arity),
      (∀ i : Fin l, IsMinor (f i.castSucc).fn (π i) (f i.succ).fn) →
      ∃ (i j : Fin (l + 1)) (hij : i < j),
        (Finset.image (composeMinorChain (n := fun m ↦ (f m).arity) π (le_of_lt hij))
          (sel (f i)) ∩ sel (f j)).Nonempty

lemma hasChainMinorSelector_def {A B : Type*} {r : ℕ}
    (𝒜 : RelStruct A r) (ℬ : RelStruct B r) (k l : ℕ) :
    HasChainMinorSelector 𝒜 ℬ k l =
      (∃ sel : ∀ f : PolyElem 𝒜 ℬ, Finset (Fin f.arity),
        (∀ f, (sel f).card ≤ k) ∧
        ∀ (f : Fin (l + 1) → PolyElem 𝒜 ℬ)
          (π : ∀ i : Fin l, Fin (f i.castSucc).arity → Fin (f i.succ).arity),
          (∀ i : Fin l, IsMinor (f i.castSucc).fn (π i) (f i.succ).fn) →
          ∃ (i j : Fin (l + 1)) (hij : i < j),
            (Finset.image (composeMinorChain (n := fun m ↦ (f m).arity) π (le_of_lt hij))
              (sel (f i)) ∩ sel (f j)).Nonempty) := by rfl

@[simp, grind =]
lemma hasChainMinorSelector_iff {A B : Type*} {r : ℕ}
    {𝒜 : RelStruct A r} {ℬ : RelStruct B r} {k l : ℕ} :
    HasChainMinorSelector 𝒜 ℬ k l ↔
      ∃ sel : ∀ f : PolyElem 𝒜 ℬ, Finset (Fin f.arity),
        (∀ f, (sel f).card ≤ k) ∧
        ∀ (f : Fin (l + 1) → PolyElem 𝒜 ℬ)
          (π : ∀ i : Fin l, Fin (f i.castSucc).arity → Fin (f i.succ).arity),
          (∀ i : Fin l, IsMinor (f i.castSucc).fn (π i) (f i.succ).fn) →
          ∃ (i j : Fin (l + 1)) (hij : i < j),
            (Finset.image (composeMinorChain (n := fun m ↦ (f m).arity) π (le_of_lt hij))
              (sel (f i)) ∩ sel (f j)).Nonempty := Iff.rfl

/-- Cardinality-bound monotonicity for `HasChainMinorSelector`. -/
theorem HasChainMinorSelector.mono_card {A B : Type*} {r k k' l : ℕ}
    {𝒜 : RelStruct A r} {ℬ : RelStruct B r} (hk : k ≤ k')
    (h : HasChainMinorSelector 𝒜 ℬ k l) : HasChainMinorSelector 𝒜 ℬ k' l := by
  rcases hasChainMinorSelector_iff.mp h with ⟨sel, hcard, hchain⟩
  exact hasChainMinorSelector_iff.mpr ⟨sel, fun f ↦ (hcard f).trans hk, hchain⟩

/-- `HasChainMinorSelector` transfers upward along homomorphic relaxations (`𝒜 → 𝒜'` and
`ℬ' → ℬ`) by pulling back along the arity-preserving minion homomorphism `PolyElem.mapHom`. -/
theorem HasChainMinorSelector.of_hom {A B A' B' : Type*} {r k l : ℕ}
    {𝒜 : RelStruct A r} {ℬ : RelStruct B r}
    {𝒜' : RelStruct A' r} {ℬ' : RelStruct B' r}
    (hAA' : HasRelHom 𝒜 𝒜') (hB'B : HasRelHom ℬ' ℬ)
    (hsel : HasChainMinorSelector 𝒜 ℬ k l) :
    HasChainMinorSelector 𝒜' ℬ' k l := by
  rcases hasRelHom_iff.mp hAA' with ⟨g₁, hg₁⟩
  rcases hasRelHom_iff.mp hB'B with ⟨g₂, hg₂⟩
  rcases hasChainMinorSelector_iff.mp hsel with ⟨sel, hcard, hchain⟩
  refine hasChainMinorSelector_iff.mpr
    ⟨fun f' ↦ sel (f'.mapHom hg₁ hg₂), fun f' ↦ hcard (f'.mapHom hg₁ hg₂), ?_⟩
  intro f' π hπ
  exact hchain (fun m ↦ (f' m).mapHom hg₁ hg₂) π fun i ↦ IsMinor.comp_hom g₁ g₂ (hπ i)

/-- No template pair admits a chain-of-minors selector with chain length `l = 0` whenever
`Pol(𝒜, ℬ)` contains at least one positive-arity polymorphism (e.g., whenever `HasRelHom 𝒜 ℬ`). -/
theorem not_hasChainMinorSelector_zero_chain {A B : Type*} {r k : ℕ}
    {𝒜 : RelStruct A r} {ℬ : RelStruct B r} (hAB : HasRelHom 𝒜 ℬ) :
    ¬ HasChainMinorSelector 𝒜 ℬ k 0 := by
  rcases hasRelHom_iff.mp hAB with ⟨h, hh⟩
  rintro ⟨sel, _, hchain⟩
  let f₀ : PolyElem 𝒜 ℬ :=
    { arity := 1
      arity_pos := le_rfl
      fn := fun x ↦ h (x ⟨0, Nat.zero_lt_one⟩)
      isPoly := IsPolymorphism.proj_hom hh ⟨0, Nat.zero_lt_one⟩ }
  obtain ⟨i, j, hij, _⟩ := hchain (fun _ ↦ f₀) Fin.elim0 fun i ↦ Fin.elim0 i
  have hi0 : i.val = 0 := by omega
  have hj0 : j.val = 0 := by omega
  exact absurd (Fin.lt_def.mp hij) (by omega)

/-- Sharpness obstruction: if `ℬ` contains a reflexive constant tuple `(b₀, ..., b₀) ∈ ℬ.rel`
(so every constant map `A^n → {b₀}` is a polymorphism), then `(𝒜, ℬ)` fails
`HasChainMinorSelector 𝒜 ℬ k l` for ALL bounds `k, l : ℕ`. -/
theorem not_hasChainMinorSelector_of_const_tuple {A B : Type*} {r : ℕ}
    {𝒜 : RelStruct A r} {ℬ : RelStruct B r} {b₀ : B}
    (hb₀ : (fun _ : Fin r ↦ b₀) ∈ ℬ.rel) (k l : ℕ) :
    ¬ HasChainMinorSelector 𝒜 ℬ k l := by
  intro hsel
  rcases hasChainMinorSelector_iff.mp hsel with ⟨sel, hcard, hchain⟩
  let f₀ : PolyElem 𝒜 ℬ :=
    { arity := k + 1
      arity_pos := by omega
      fn := fun _ ↦ b₀
      isPoly := by rw [isPolymorphism_iff]; intro _ _; exact hb₀ }
  have hlt : (sel f₀).card < (Finset.univ : Finset (Fin (k + 1))).card := by
    have hc := hcard f₀
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le hc
  have hsdiff : ((Finset.univ : Finset (Fin (k + 1))) \ sel f₀).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hlt)
  obtain ⟨z₀, hz₀⟩ := hsdiff
  have hz₀_not_mem : z₀ ∉ sel f₀ := (Finset.mem_sdiff.mp hz₀).2
  obtain ⟨i, j, hij, x, hx⟩ := hchain (fun _ ↦ f₀) (fun _ _ ↦ z₀)
    (fun _ ↦ isMinor_iff.mpr fun _ ↦ rfl)
  rcases Finset.mem_inter.mp hx with ⟨hx_img, hx_sel⟩
  rcases Finset.mem_image.mp hx_img with ⟨y, _, hyx⟩
  rcases j with ⟨jval, hj⟩
  cases jval with
  | zero =>
    change i.val < 0 at hij
    omega
  | succ m =>
    have hik : i ≤ (⟨m, by omega⟩ : Fin l).castSucc := by
      change i.val ≤ m
      change i.val < m + 1 at hij
      omega
    have heq : composeMinorChain (n := fun _ : Fin (l + 1) ↦ k + 1)
        (fun _ _ ↦ z₀) (le_of_lt hij) y = z₀ :=
      composeMinorChain_step_right (n := fun _ : Fin (l + 1) ↦ k + 1) (fun _ _ ↦ z₀) hik y
    rw [heq] at hyx
    subst hyx
    exact hz₀_not_mem hx_sel

end Computability
