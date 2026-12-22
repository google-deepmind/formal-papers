module

public import PaperLib.Combinatorics.BooleanFunction.DirectionalDerivative
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Maiorana–McFarland Classes, $(P_1)$ Permutations, and Nyberg Inversion

This module develops $\mathcal{M}$-subspaces, the strict and completed Maiorana–McFarland
($\mathcal{M}$, $\mathcal{M}^\#$) and generalized Maiorana–McFarland ($\mathcal{GMM}_{m+k}$,
$\mathcal{GMM}_{m+k}^\#$) hierarchies, properties $(P_1^*)$ and $(P_1)$ controlling canonical
$\mathcal{M}$-subspaces, and Nyberg's finite-field inversion permutations:

1. **$\mathcal{M}$-subspaces over $\mathbb{F}_2$-vector spaces**: `BooleanFunction.IsMSubspace`,
   monotonicity, automatic satisfaction on subspaces of dimension at most $1$, affine-perturbation
   invariance, and extended affine transport.
2. **Block equivalences, canonical subspaces, and $\mathcal{M}$ / $\mathcal{GMM}$ classes**:
   `BooleanFunction.finCastLinearEquiv`, `BooleanFunction.blockSplitEquiv`,
   `BooleanFunction.evenBlockEquiv`, `BooleanFunction.equalBlockEquiv`,
   `BooleanFunction.canonicalProdMSubspace`, `BooleanFunction.canonicalMSubspace`,
   `BooleanFunction.canonicalEvenMSubspace`, `BooleanFunction.canonicalEqualMSubspace`,
   `BooleanFunction.mmProdForm`, `BooleanFunction.mmForm`, `BooleanFunction.evenMMForm`,
   `BooleanFunction.equalMMForm`, `BooleanFunction.mmClass`, `BooleanFunction.mmCompletedClass`,
   `BooleanFunction.gmmClass`, and `BooleanFunction.gmmCompletedClass`.
3. **Derivatives, Walsh spectrum, Carlet's $\mathcal{GMM}_{m+k}^\#$ criterion, and Dillon's
   $\mathcal{M}^\#$ criterion**: directional derivatives and Walsh–Hadamard transforms of
   Maiorana–McFarland forms, strict $\mathcal{M}$ bentness and dual formula, Carlet's
   $\mathcal{M}$-subspace characterizations and hierarchy monotonicity, the $m$-dimensional bound on
   $\mathcal{M}$-subspaces of bent functions, and Dillon's criterion for $\mathcal{M}^\#$.
4. **Properties $(P_1^*)$ and $(P_1)$, canonical $\mathcal{M}$-subspace uniqueness, Nyberg
   inversion, and sharpness witnesses**: `BooleanFunction.HasPropP1Star`,
   `BooleanFunction.HasPropP1`, absence of nonzero linear structures ($p \ge 2$), dimension bound
   and hyperplane-orthogonality uniqueness criterion, unconditional uniqueness for $(P_1)$
   permutations ($m \ge 2$), non-existence on $\mathbb{F}_2^2$, `BooleanFunction.nybergPerm`
   ($m \ge 3$), and sharpness witnesses at $m = 1$ and $m = 3$ (`BooleanFunction.cubicP1Map`).

## Main declarations

- `BooleanFunction.IsMSubspace`, `BooleanFunction.isMSubspace_of_finrank_le_one`,
  `BooleanFunction.isMSubspace_comp_linearEquiv_add_iff`.
- `BooleanFunction.finCastLinearEquiv`, `BooleanFunction.blockSplitEquiv`,
  `BooleanFunction.evenBlockEquiv`, `BooleanFunction.equalBlockEquiv`,
  `BooleanFunction.canonicalProdMSubspace`, `BooleanFunction.canonicalMSubspace`,
  `BooleanFunction.canonicalEvenMSubspace`, `BooleanFunction.canonicalEqualMSubspace`,
  `BooleanFunction.mmProdForm`, `BooleanFunction.mmForm`, `BooleanFunction.evenMMForm`,
  `BooleanFunction.equalMMForm`, `BooleanFunction.mmClass`, `BooleanFunction.mmCompletedClass`,
  `BooleanFunction.gmmClass`, `BooleanFunction.gmmCompletedClass`.
- `BooleanFunction.secondDeriv_mmProdForm`, `BooleanFunction.walshHadamardInt_mmForm`,
  `BooleanFunction.isBentZMod2_equalMMForm_iff`, `BooleanFunction.bentDualZMod2_equalMMForm`,
  `BooleanFunction.mem_gmmClass_iff_isMSubspace_canonicalEvenMSubspace`,
  `BooleanFunction.mem_gmmCompletedClass_iff_exists_isMSubspace_finrank_eq`,
  `BooleanFunction.finrank_le_of_isBentZMod2_of_isMSubspace`,
  `BooleanFunction.mem_mmCompletedClass_iff`.
- `BooleanFunction.HasPropP1Star`, `BooleanFunction.HasPropP1`,
  `BooleanFunction.hasNoNonzeroLinearStructures_of_hasPropP1Star`,
  `BooleanFunction.finrank_le_of_hasPropP1Star_of_isMSubspace_evenMMForm`,
  `BooleanFunction.unique_canonicalEvenMSubspace_evenMMForm_iff`,
  `BooleanFunction.eq_canonicalEqualMSubspace_of_hasPropP1_of_bijective`,
  `BooleanFunction.not_hasPropP1_of_bijective_fin_two`, `BooleanFunction.nybergPerm`,
  `BooleanFunction.hasPropP1_nybergPerm`, `BooleanFunction.exists_bijective_hasPropP1`,
  `BooleanFunction.cubicP1Map`.

## References

* Sadmir Kudin, Enes Pasalic, Alexandr Polujan, Fengrong Zhang, Haixia Zhao, *Almost
  Maiorana-McFarland bent functions*, arXiv:2508.14265 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

open Finset

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma add_self_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  simpa [add_smul] using (by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] :
    ((1 : ZMod 2) + 1) • x = 0)

private lemma eq_of_add_eq_zero_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] {x y : G}
    (h : x + y = 0) : x = y := by
  simpa [add_assoc, add_self_zmod2] using congrArg (· + y) h

/-! ### Pair Linear Independence over $\mathbb{F}_2$ and $\mathcal{M}$-Subspaces -/

section MSubspaces

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W]

/-- Over $\mathbb{F}_2$, a pair of vectors $(v, w)$ is linearly independent if and only if
$v \ne 0$, $w \ne 0$, and $v \ne w$. -/
theorem linearIndependent_pair_zmod2_iff {v w : V} :
    LinearIndependent (ZMod 2) ![v, w] ↔ v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w := by
  rw [Fintype.linearIndependent_iff]
  simp_rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun h ↦ ⟨fun hv ↦ ?_, fun hw ↦ ?_, fun hvw ↦ ?_⟩, ?_⟩
  · simpa using h ![1, 0] (by simp [hv]) 0
  · simpa using h ![0, 1] (by simp [hw]) 1
  · simpa using h ![1, 1] (by simp [hvw, add_self_zmod2]) 0
  · rintro ⟨hv, hw, hvw⟩ g hg i
    rcases zmod2_eq_zero_or_one (g 0) with hg0 | hg0 <;>
      rcases zmod2_eq_zero_or_one (g 1) with hg1 | hg1
    · fin_cases i <;> assumption
    · rw [hg0, hg1, zero_smul, one_smul, zero_add] at hg; exact False.elim (hw hg)
    · rw [hg0, hg1, one_smul, zero_smul, add_zero] at hg; exact False.elim (hv hg)
    · rw [hg0, hg1, one_smul, one_smul] at hg; exact False.elim (hvw (eq_of_add_eq_zero_zmod2 hg))

private lemma eq_zero_or_eq_of_finrank_le_one {U : Type*} [AddCommGroup U] [Module (ZMod 2) U]
    [Module.Finite (ZMod 2) U] (hU : Module.finrank (ZMod 2) U ≤ 1) (u v : U) :
    u = 0 ∨ v = 0 ∨ u = v := by
  by_contra! h
  have hcard := (linearIndependent_pair_zmod2_iff.mpr ⟨h.1, h.2.1, h.2.2⟩).fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard; omega

/-- An $\mathbb{F}_2$-linear subspace $U \le V$ is an *$\mathcal{M}$-subspace* of $f : V \to W$ if
$D_a D_b f = 0$ for all $a, b \in U$. -/
def IsMSubspace (f : V → W) (U : Submodule (ZMod 2) V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, secondDeriv a b f = 0

/-- Definitional unfolding of `BooleanFunction.IsMSubspace`. -/
lemma isMSubspace_def (f : V → W) (U : Submodule (ZMod 2) V) :
    IsMSubspace f U = (∀ a ∈ U, ∀ b ∈ U, secondDeriv a b f = 0) := rfl

/-- Characterization of `BooleanFunction.IsMSubspace` by vanishing second derivatives along $U$. -/
@[simp, grind =] lemma isMSubspace_iff {f : V → W} {U : Submodule (ZMod 2) V} :
    IsMSubspace f U ↔ ∀ a ∈ U, ∀ b ∈ U, secondDeriv a b f = 0 := Iff.rfl

/-- Pointwise characterization of `BooleanFunction.IsMSubspace`. -/
lemma isMSubspace_iff_apply {f : V → W} {U : Submodule (ZMod 2) V} :
    IsMSubspace f U ↔ ∀ a ∈ U, ∀ b ∈ U, ∀ x : V, secondDeriv a b f x = 0 := by simp [funext_iff]

/-- Every subspace of an $\mathcal{M}$-subspace of $f$ is again an $\mathcal{M}$-subspace of $f$. -/
theorem IsMSubspace.mono {f : V → W} {U₁ U₂ : Submodule (ZMod 2) V} (hU : U₁ ≤ U₂)
    (hf : IsMSubspace f U₂) : IsMSubspace f U₁ := fun a ha b hb ↦ hf a (hU ha) b (hU hb)

/-- The trivial subspace $\bot$ is an $\mathcal{M}$-subspace of every mapping $f$. -/
@[grind =] theorem isMSubspace_bot [Module (ZMod 2) W] (f : V → W) : IsMSubspace f ⊥ := by
  intro a ha b _; rw [Submodule.mem_bot] at ha; subst ha; exact secondDeriv_zero_left b f

/-- Every finite $\mathbb{F}_2$-subspace $U$ of dimension at most $1$ is automatically an
$\mathcal{M}$-subspace of every mapping $f : V \to W$ into an $\mathbb{F}_2$-module $W$. -/
theorem isMSubspace_of_finrank_le_one [Module (ZMod 2) W] (f : V → W) (U : Submodule (ZMod 2) V)
    [Module.Finite (ZMod 2) U] (hU : Module.finrank (ZMod 2) U ≤ 1) : IsMSubspace f U := by
  intro a ha b hb
  rcases eq_zero_or_eq_of_finrank_le_one hU ⟨a, ha⟩ ⟨b, hb⟩ with h0 | h0 | heq
  · rw [show a = 0 from congrArg Subtype.val h0, secondDeriv_zero_left]
  · rw [show b = 0 from congrArg Subtype.val h0, secondDeriv_zero_right]
  · rw [show a = b from congrArg Subtype.val heq, secondDeriv_self]

/-- Perturbing $f$ by a mapping $g$ whose second derivatives all vanish preserves any
$\mathcal{M}$-subspace $U$. -/
theorem IsMSubspace.add_of_secondDeriv_eq_zero {f g : V → W} {U : Submodule (ZMod 2) V}
    (hf : IsMSubspace f U) (hg : ∀ a b : V, secondDeriv a b g = 0) :
    IsMSubspace (fun x ↦ f x + g x) U := by
  intro a ha b hb; change secondDeriv a b (f + g) = 0
  rw [secondDeriv_add_right, hf a ha b hb, hg a b, add_zero]

end MSubspaces

section MSubspaceTransport

private lemma firstDeriv_comp_addMonoidHom_translate {V₁ V₂ W F : Type*} [AddCommGroup V₁]
    [AddCommGroup V₂] [AddCommGroup W] [FunLike F V₁ V₂] [AddMonoidHomClass F V₁ V₂]
    (f : V₂ → W) (L : F) (u : V₂) (a z : V₁) :
    firstDeriv a (fun z ↦ f (L z + u)) z = firstDeriv (L a) f (L z + u) := by
  rw [firstDeriv_apply, firstDeriv_apply, map_add, add_right_comm (L z) (L a) u]

private lemma secondDeriv_comp_addMonoidHom_translate {V₁ V₂ W F : Type*} [AddCommGroup V₁]
    [AddCommGroup V₂] [AddCommGroup W] [FunLike F V₁ V₂] [AddMonoidHomClass F V₁ V₂]
    (f : V₂ → W) (L : F) (u : V₂) (a b z : V₁) :
    secondDeriv a b (fun z ↦ f (L z + u)) z = secondDeriv (L a) (L b) f (L z + u) := by
  rw [secondDeriv_def, secondDeriv_def,
    show firstDeriv b (fun z ↦ f (L z + u)) = fun z ↦ firstDeriv (L b) f (L z + u) from
      funext (firstDeriv_comp_addMonoidHom_translate f L u b),
    firstDeriv_comp_addMonoidHom_translate]

private lemma isMSubspace_comp_linearEquiv_translate_iff {V₁ V₂ W : Type*} [AddCommGroup V₁]
    [Module (ZMod 2) V₁] [AddCommGroup V₂] [Module (ZMod 2) V₂] [AddCommGroup W]
    (f : V₂ → W) (A : V₁ ≃ₗ[ZMod 2] V₂) (u : V₂) (V : Submodule (ZMod 2) V₁) :
    IsMSubspace (fun z ↦ f (A z + u)) V ↔ IsMSubspace f (V.map A.toLinearMap) := by
  rw [isMSubspace_iff_apply, isMSubspace_iff_apply]; constructor
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ y
    have hz := h a ha b hb (A.symm (y + u))
    rw [secondDeriv_comp_addMonoidHom_translate f A u a b] at hz
    simpa [LinearEquiv.apply_symm_apply, add_assoc, add_self_zmod2] using hz
  · intro h a ha b hb z
    rw [secondDeriv_comp_addMonoidHom_translate f A u a b]
    exact h (A a) ⟨a, ha, rfl⟩ (A b) ⟨b, hb, rfl⟩ (A z + u)

/-- Extended affine invariance of $\mathcal{M}$-subspaces: for $g(z) = f(A(z) + u) + c \cdot z + d$
with $A \in \mathrm{GL}(\mathbb{F}_2^n)$, a subspace $V \le \mathbb{F}_2^n$ is an
$\mathcal{M}$-subspace of $g$ if and only if $A(V)$ is an $\mathcal{M}$-subspace of $f$. -/
theorem isMSubspace_comp_linearEquiv_add_iff {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) (u c : Fin n → ZMod 2) (d : ZMod 2)
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    IsMSubspace (fun z ↦ f (A z + u) + dotProduct c z + d) V ↔
      IsMSubspace f (V.map A.toLinearMap) := by
  have haff : ∀ a b : Fin n → ZMod 2, secondDeriv a b (fun z ↦ dotProduct c z + d) = 0 :=
    (forall_secondDeriv_eq_zero_iff_exists_linearMap _).mpr
      ⟨dotProductDualEquiv n c, fun z ↦ by simp⟩
  rw [show (fun z ↦ f (A z + u) + dotProduct c z + d) =
      fun z ↦ f (A z + u) + (dotProduct c z + d) from funext fun _ ↦ add_assoc _ _ _,
    ← isMSubspace_comp_linearEquiv_translate_iff f A u V]
  refine ⟨fun h ↦ ?_, fun h ↦ h.add_of_secondDeriv_eq_zero haff⟩
  convert h.add_of_secondDeriv_eq_zero haff using 1
  ext z; rw [add_assoc, add_self_zmod2, add_zero]

end MSubspaceTransport

/-! ### Block Equivalences, Canonical Subspaces, and $\mathcal{M}$ / $\mathcal{GMM}$ Classes -/

section BlockDecompositionsAndClasses

/-- Coordinate reindexing $\mathbb{F}_2$-linear equivalence induced by $a = b$. -/
def finCastLinearEquiv {a b : ℕ} (h : a = b) : (Fin a → ZMod 2) ≃ₗ[ZMod 2] (Fin b → ZMod 2) where
  toFun z i := z (Fin.cast h.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z i := z (Fin.cast h i)
  left_inv z := by ext i; simp
  right_inv z := by ext i; simp

@[simp, grind =] lemma finCastLinearEquiv_apply {a b : ℕ} (h : a = b) (z : Fin a → ZMod 2)
    (i : Fin b) : finCastLinearEquiv h z i = z (Fin.cast h.symm i) := rfl

@[simp, grind =] lemma finCastLinearEquiv_symm {a b : ℕ} (h : a = b) :
    (finCastLinearEquiv h).symm = finCastLinearEquiv h.symm := rfl

lemma finCastLinearEquiv_symm_apply {a b : ℕ} (h : a = b) (z : Fin b → ZMod 2) (i : Fin a) :
    (finCastLinearEquiv h).symm z i = z (Fin.cast h i) := rfl

@[simp, grind =] lemma dotProduct_finCastLinearEquiv {a b : ℕ} (h : a = b) (z w : Fin a → ZMod 2) :
    dotProduct (finCastLinearEquiv h z) (finCastLinearEquiv h w) = dotProduct z w := by subst h; rfl

lemma walshHadamardInt_comp_finCastLinearEquiv {a b : ℕ} (h : a = b)
    (g : (Fin b → ZMod 2) → ZMod 2) (ω : Fin a → ZMod 2) :
    walshHadamardInt (fun x ↦ g (finCastLinearEquiv h x)) ω =
      walshHadamardInt g (finCastLinearEquiv h ω) := by subst h; rfl

lemma isBentZMod2_comp_finCastLinearEquiv_iff {a b : ℕ} (h : a = b)
    (g : (Fin b → ZMod 2) → ZMod 2) :
    IsBentZMod2 (fun x ↦ g (finCastLinearEquiv h x)) ↔ IsBentZMod2 g := by subst h; rfl

/-- Block coordinate splitting $\mathbb{F}_2^p \times \mathbb{F}_2^q \simeq_{\mathbb{F}_2}
\mathbb{F}_2^{p+q}$ via `Fin.addCases`. -/
def blockSplitEquiv (p q : ℕ) :
    ((Fin p → ZMod 2) × (Fin q → ZMod 2)) ≃ₗ[ZMod 2] (Fin (p + q) → ZMod 2) where
  toFun xy := Fin.addCases xy.1 xy.2
  map_add' _ _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  map_smul' _ _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp
  invFun z := (fun i ↦ z (Fin.castAdd q i), fun j ↦ z (Fin.natAdd p j))
  left_inv _ := by ext <;> simp
  right_inv _ := by ext k; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) k <;> simp

lemma blockSplitEquiv_def (p q : ℕ) (xy : (Fin p → ZMod 2) × (Fin q → ZMod 2)) :
    blockSplitEquiv p q xy = Fin.addCases xy.1 xy.2 := rfl

lemma blockSplitEquiv_symm_def (p q : ℕ) (z : Fin (p + q) → ZMod 2) :
    (blockSplitEquiv p q).symm z = (fun i ↦ z (Fin.castAdd q i), fun j ↦ z (Fin.natAdd p j)) := rfl

@[simp, grind =] lemma blockSplitEquiv_castAdd (p q : ℕ) (xy : (Fin p → ZMod 2) × (Fin q → ZMod 2))
    (i : Fin p) : blockSplitEquiv p q xy (Fin.castAdd q i) = xy.1 i := by simp [blockSplitEquiv_def]

@[simp, grind =] lemma blockSplitEquiv_natAdd (p q : ℕ) (xy : (Fin p → ZMod 2) × (Fin q → ZMod 2))
    (j : Fin q) : blockSplitEquiv p q xy (Fin.natAdd p j) = xy.2 j := by simp [blockSplitEquiv_def]

@[simp, grind =] lemma blockSplitEquiv_symm_fst (p q : ℕ) (z : Fin (p + q) → ZMod 2) (i : Fin p) :
    ((blockSplitEquiv p q).symm z).1 i = z (Fin.castAdd q i) := rfl

@[simp, grind =] lemma blockSplitEquiv_symm_snd (p q : ℕ) (z : Fin (p + q) → ZMod 2) (j : Fin q) :
    ((blockSplitEquiv p q).symm z).2 j = z (Fin.natAdd p j) := rfl

/-- Orthogonal block decomposition of the dot product under `BooleanFunction.blockSplitEquiv`. -/
@[simp, grind =] theorem dotProduct_blockSplitEquiv (p q : ℕ) (x x' : Fin p → ZMod 2)
    (y y' : Fin q → ZMod 2) :
    dotProduct (blockSplitEquiv p q (x, y)) (blockSplitEquiv p q (x', y')) =
      dotProduct x x' + dotProduct y y' := by
  simp only [dotProduct, Fin.sum_univ_add, blockSplitEquiv_castAdd, blockSplitEquiv_natAdd]

/-- Even-dimension $(m - k, m + k)$ block decomposition
$\mathbb{F}_2^{m-k} \times \mathbb{F}_2^{m+k} \simeq_{\mathbb{F}_2} \mathbb{F}_2^{2m}$
($k \le m$). -/
def evenBlockEquiv (m k : ℕ) (hk : k ≤ m) :
    ((Fin (m - k) → ZMod 2) × (Fin (m + k) → ZMod 2)) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) :=
  (blockSplitEquiv (m - k) (m + k)).trans (finCastLinearEquiv (by omega))

lemma evenBlockEquiv_def (m k : ℕ) (hk : k ≤ m) :
    evenBlockEquiv m k hk =
      (blockSplitEquiv (m - k) (m + k)).trans (finCastLinearEquiv (by omega)) := rfl

/-- Orthogonal block decomposition of the dot product under `BooleanFunction.evenBlockEquiv`. -/
@[simp, grind =] theorem dotProduct_evenBlockEquiv (m k : ℕ) (hk : k ≤ m)
    (x x' : Fin (m - k) → ZMod 2) (y y' : Fin (m + k) → ZMod 2) :
    dotProduct (evenBlockEquiv m k hk (x, y)) (evenBlockEquiv m k hk (x', y')) =
      dotProduct x x' + dotProduct y y' := by simp [evenBlockEquiv_def]

/-- Equal-halves $(m, m)$ block decomposition
$\mathbb{F}_2^m \times \mathbb{F}_2^m \simeq_{\mathbb{F}_2} \mathbb{F}_2^{2m}$. -/
def equalBlockEquiv (m : ℕ) :
    ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2) :=
  evenBlockEquiv m 0 (Nat.zero_le m)

lemma equalBlockEquiv_def (m : ℕ) : equalBlockEquiv m = evenBlockEquiv m 0 (Nat.zero_le m) := rfl

/-- Orthogonal block decomposition of the dot product under `BooleanFunction.equalBlockEquiv`. -/
@[simp, grind =] theorem dotProduct_equalBlockEquiv (m : ℕ) (x x' y y' : Fin m → ZMod 2) :
    dotProduct (equalBlockEquiv m (x, y)) (equalBlockEquiv m (x', y')) =
      dotProduct x x' + dotProduct y y' :=
  dotProduct_evenBlockEquiv m 0 (Nat.zero_le m) x x' y y'

/-- Canonical $p$-dimensional first-factor subspace
$\mathbb{F}_2^p \times \{0_q\} \le \mathbb{F}_2^p \times \mathbb{F}_2^q$. -/
def canonicalProdMSubspace (p q : ℕ) :
    Submodule (ZMod 2) ((Fin p → ZMod 2) × (Fin q → ZMod 2)) := Submodule.prod ⊤ ⊥

lemma canonicalProdMSubspace_def (p q : ℕ) : canonicalProdMSubspace p q = Submodule.prod ⊤ ⊥ := rfl

@[simp, grind =] lemma mem_canonicalProdMSubspace_iff (p q : ℕ)
    (xy : (Fin p → ZMod 2) × (Fin q → ZMod 2)) : xy ∈ canonicalProdMSubspace p q ↔ xy.2 = 0 := by
  simp [canonicalProdMSubspace_def, Submodule.mem_prod]

@[simp] lemma finrank_canonicalProdMSubspace (p q : ℕ) :
    Module.finrank (ZMod 2) (canonicalProdMSubspace p q) = p := by
  let e : ↥(canonicalProdMSubspace p q) ≃ₗ[ZMod 2] (Fin p → ZMod 2) :=
    { toFun := fun u ↦ u.val.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ ⟨(x, 0), by simp⟩
      left_inv := fun ⟨⟨_, y⟩, hxy⟩ ↦ by
        simp only [mem_canonicalProdMSubspace_iff] at hxy; subst hxy; rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Canonical $p$-dimensional subspace $\mathbb{F}_2^p \times \{0_q\} \le \mathbb{F}_2^{p+q}$. -/
def canonicalMSubspace (p q : ℕ) : Submodule (ZMod 2) (Fin (p + q) → ZMod 2) :=
  (canonicalProdMSubspace p q).map (blockSplitEquiv p q).toLinearMap

lemma canonicalMSubspace_def (p q : ℕ) :
    canonicalMSubspace p q = (canonicalProdMSubspace p q).map (blockSplitEquiv p q).toLinearMap :=
  rfl

@[simp, grind =] lemma blockSplitEquiv_mem_canonicalMSubspace_iff (p q : ℕ) (x : Fin p → ZMod 2)
    (y : Fin q → ZMod 2) : blockSplitEquiv p q (x, y) ∈ canonicalMSubspace p q ↔ y = 0 := by
  rw [canonicalMSubspace_def]
  refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun hy ↦ ⟨(x, y), by simp [hy], rfl⟩⟩
  obtain rfl := (blockSplitEquiv p q).injective heq; simpa using hu

lemma mem_canonicalMSubspace_iff (p q : ℕ) (z : Fin (p + q) → ZMod 2) :
    z ∈ canonicalMSubspace p q ↔ ∀ j : Fin q, z (Fin.natAdd p j) = 0 := by
  conv_lhs => rw [← (blockSplitEquiv p q).apply_symm_apply z]
  rw [blockSplitEquiv_mem_canonicalMSubspace_iff, funext_iff]; rfl

@[simp] lemma finrank_canonicalMSubspace (p q : ℕ) :
    Module.finrank (ZMod 2) (canonicalMSubspace p q) = p := by
  rw [canonicalMSubspace_def, LinearEquiv.finrank_map_eq, finrank_canonicalProdMSubspace]

/-- Canonical $(m - k)$-dimensional subspace
$\mathbb{F}_2^{m-k} \times \{0_{m+k}\} \le \mathbb{F}_2^{2m}$ for $k \le m$. -/
def canonicalEvenMSubspace (m k : ℕ) (hk : k ≤ m) : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2) :=
  (canonicalProdMSubspace (m - k) (m + k)).map (evenBlockEquiv m k hk).toLinearMap

lemma canonicalEvenMSubspace_def (m k : ℕ) (hk : k ≤ m) :
    canonicalEvenMSubspace m k hk =
      (canonicalProdMSubspace (m - k) (m + k)).map (evenBlockEquiv m k hk).toLinearMap := rfl

@[simp, grind =] lemma evenBlockEquiv_mem_canonicalEvenMSubspace_iff (m k : ℕ) (hk : k ≤ m)
    (x : Fin (m - k) → ZMod 2) (y : Fin (m + k) → ZMod 2) :
    evenBlockEquiv m k hk (x, y) ∈ canonicalEvenMSubspace m k hk ↔ y = 0 := by
  rw [canonicalEvenMSubspace_def]
  refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun hy ↦ ⟨(x, y), by simp [hy], rfl⟩⟩
  obtain rfl := (evenBlockEquiv m k hk).injective heq; simpa using hu

lemma mem_canonicalEvenMSubspace_iff_forall_ge (m k : ℕ) (hk : k ≤ m) (z : Fin (2 * m) → ZMod 2) :
    z ∈ canonicalEvenMSubspace m k hk ↔ ∀ i : Fin (2 * m), m - k ≤ i.val → z i = 0 := by
  have hcast : (m - k) + (m + k) = 2 * m := by omega
  conv_lhs => rw [← (evenBlockEquiv m k hk).apply_symm_apply z]
  rw [evenBlockEquiv_mem_canonicalEvenMSubspace_iff, funext_iff]
  simp only [evenBlockEquiv_def, LinearEquiv.symm_trans_apply, finCastLinearEquiv_symm,
    finCastLinearEquiv_apply, blockSplitEquiv_symm_snd, Pi.zero_apply]
  refine ⟨fun h i hi ↦ ?_, fun h j ↦ h (Fin.cast hcast (Fin.natAdd (m - k) j)) (by simp)⟩
  let j : Fin (m + k) := ⟨i.val - (m - k), by omega⟩
  have hj : Fin.cast hcast (Fin.natAdd (m - k) j) = i := by ext; simp [j]; omega
  simpa [hj] using h j

@[simp] lemma finrank_canonicalEvenMSubspace (m k : ℕ) (hk : k ≤ m) :
    Module.finrank (ZMod 2) (canonicalEvenMSubspace m k hk) = m - k := by
  rw [canonicalEvenMSubspace_def, LinearEquiv.finrank_map_eq, finrank_canonicalProdMSubspace]

/-- Canonical $m$-dimensional subspace $\mathbb{F}_2^m \times \{0_m\} \le \mathbb{F}_2^{2m}$. -/
def canonicalEqualMSubspace (m : ℕ) : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2) :=
  canonicalEvenMSubspace m 0 (Nat.zero_le m)

lemma canonicalEqualMSubspace_def (m : ℕ) :
    canonicalEqualMSubspace m = canonicalEvenMSubspace m 0 (Nat.zero_le m) := rfl

@[simp, grind =] lemma equalBlockEquiv_mem_canonicalEqualMSubspace_iff (m : ℕ)
    (x y : Fin m → ZMod 2) :
    equalBlockEquiv m (x, y) ∈ canonicalEqualMSubspace m ↔ y = 0 :=
  evenBlockEquiv_mem_canonicalEvenMSubspace_iff m 0 (Nat.zero_le m) x y

@[simp] lemma finrank_canonicalEqualMSubspace (m : ℕ) :
    Module.finrank (ZMod 2) (canonicalEqualMSubspace m) = m :=
  finrank_canonicalEvenMSubspace m 0 (Nat.zero_le m)

/-- Maiorana–McFarland-type Boolean function $(x, y) \mapsto x \cdot \varphi(y) + h(y)$ on
$\mathbb{F}_2^p \times \mathbb{F}_2^q$. -/
def mmProdForm {p q : ℕ} (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2))
    (h : (Fin q → ZMod 2) → ZMod 2) (xy : (Fin p → ZMod 2) × (Fin q → ZMod 2)) : ZMod 2 :=
  dotProduct xy.1 (φ xy.2) + h xy.2

lemma mmProdForm_def {p q : ℕ} (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2))
    (h : (Fin q → ZMod 2) → ZMod 2) (xy : (Fin p → ZMod 2) × (Fin q → ZMod 2)) :
    mmProdForm φ h xy = dotProduct xy.1 (φ xy.2) + h xy.2 := rfl

@[simp, grind =] lemma mmProdForm_apply {p q : ℕ} (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2))
    (h : (Fin q → ZMod 2) → ZMod 2) (x : Fin p → ZMod 2) (y : Fin q → ZMod 2) :
    mmProdForm φ h (x, y) = dotProduct x (φ y) + h y := rfl

/-- Maiorana–McFarland-type Boolean function on $\mathbb{F}_2^{p+q}$ via
`BooleanFunction.blockSplitEquiv`. -/
def mmForm {p q : ℕ} (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2))
    (h : (Fin q → ZMod 2) → ZMod 2) (z : Fin (p + q) → ZMod 2) : ZMod 2 :=
  mmProdForm φ h ((blockSplitEquiv p q).symm z)

lemma mmForm_def {p q : ℕ} (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2))
    (h : (Fin q → ZMod 2) → ZMod 2) (z : Fin (p + q) → ZMod 2) :
    mmForm φ h z = mmProdForm φ h ((blockSplitEquiv p q).symm z) := rfl

@[simp, grind =] lemma mmForm_blockSplitEquiv {p q : ℕ} (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2))
    (h : (Fin q → ZMod 2) → ZMod 2) (x : Fin p → ZMod 2) (y : Fin q → ZMod 2) :
    mmForm φ h (blockSplitEquiv p q (x, y)) = dotProduct x (φ y) + h y := by simp [mmForm_def]

/-- Generalized Maiorana–McFarland Boolean function on $\mathbb{F}_2^{2m}$ for $k \le m$. -/
def evenMMForm {m k : ℕ} (hk : k ≤ m) (φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2))
    (h : (Fin (m + k) → ZMod 2) → ZMod 2) (z : Fin (2 * m) → ZMod 2) : ZMod 2 :=
  mmProdForm φ h ((evenBlockEquiv m k hk).symm z)

lemma evenMMForm_def {m k : ℕ} (hk : k ≤ m) (φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2))
    (h : (Fin (m + k) → ZMod 2) → ZMod 2) (z : Fin (2 * m) → ZMod 2) :
    evenMMForm hk φ h z = mmProdForm φ h ((evenBlockEquiv m k hk).symm z) := rfl

@[simp, grind =] lemma evenMMForm_evenBlockEquiv {m k : ℕ} (hk : k ≤ m)
    (φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)) (h : (Fin (m + k) → ZMod 2) → ZMod 2)
    (x : Fin (m - k) → ZMod 2) (y : Fin (m + k) → ZMod 2) :
    evenMMForm hk φ h (evenBlockEquiv m k hk (x, y)) = dotProduct x (φ y) + h y := by
  simp [evenMMForm_def]

/-- Equal-halves Maiorana–McFarland Boolean function $f(x, y) = x \cdot \pi(y) + h(y)$ on
$\mathbb{F}_2^{2m}$. -/
def equalMMForm {m : ℕ} (π : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (h : (Fin m → ZMod 2) → ZMod 2) : (Fin (2 * m) → ZMod 2) → ZMod 2 :=
  evenMMForm (Nat.zero_le m) π h

lemma equalMMForm_def {m : ℕ} (π : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (h : (Fin m → ZMod 2) → ZMod 2) : equalMMForm π h = evenMMForm (Nat.zero_le m) π h := rfl

@[simp, grind =] lemma equalMMForm_equalBlockEquiv {m : ℕ}
    (π : (Fin m → ZMod 2) → (Fin m → ZMod 2)) (h : (Fin m → ZMod 2) → ZMod 2)
    (x y : Fin m → ZMod 2) :
    equalMMForm π h (equalBlockEquiv m (x, y)) = dotProduct x (π y) + h y :=
  evenMMForm_evenBlockEquiv (Nat.zero_le m) π h x y

/-- Strict Maiorana–McFarland bent class $\mathcal{M} \subseteq \mathcal{B}_{2m}$. -/
def mmClass (m : ℕ) : Set ((Fin (2 * m) → ZMod 2) → ZMod 2) :=
  {f | ∃ (π : (Fin m → ZMod 2) → (Fin m → ZMod 2)) (h : (Fin m → ZMod 2) → ZMod 2),
    Function.Bijective π ∧ f = equalMMForm π h}

lemma mmClass_def (m : ℕ) :
    mmClass m = {f | ∃ (π : (Fin m → ZMod 2) → (Fin m → ZMod 2)) (h : (Fin m → ZMod 2) → ZMod 2),
      Function.Bijective π ∧ f = equalMMForm π h} := rfl

@[simp, grind =] lemma mem_mmClass_iff {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2} :
    f ∈ mmClass m ↔ ∃ (π : (Fin m → ZMod 2) → (Fin m → ZMod 2)) (h : (Fin m → ZMod 2) → ZMod 2),
      Function.Bijective π ∧ f = equalMMForm π h := Iff.rfl

/-- Completed Maiorana–McFarland bent class $\mathcal{M}^\# := (\mathcal{M})^\#$. -/
def mmCompletedClass (m : ℕ) : Set ((Fin (2 * m) → ZMod 2) → ZMod 2) := eaClosure (mmClass m)

lemma mmCompletedClass_def (m : ℕ) : mmCompletedClass m = eaClosure (mmClass m) := rfl

lemma mem_mmCompletedClass_iff_exists_isEAEquivalent {m : ℕ}
    {f : (Fin (2 * m) → ZMod 2) → ZMod 2} :
    f ∈ mmCompletedClass m ↔ ∃ g ∈ mmClass m, IsEAEquivalent g f := Iff.rfl

/-- Strict generalized Maiorana–McFarland class $\mathcal{GMM}_{m+k}$ (requiring $k \le m$). -/
def gmmClass (m k : ℕ) : Set ((Fin (2 * m) → ZMod 2) → ZMod 2) :=
  {f | ∃ hk : k ≤ m, ∃ (φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2))
    (h : (Fin (m + k) → ZMod 2) → ZMod 2), f = evenMMForm hk φ h}

lemma gmmClass_def (m k : ℕ) :
    gmmClass m k = {f | ∃ hk : k ≤ m, ∃ (φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2))
      (h : (Fin (m + k) → ZMod 2) → ZMod 2), f = evenMMForm hk φ h} := rfl

@[simp, grind =] lemma mem_gmmClass_iff {m k : ℕ} (hk : k ≤ m)
    {f : (Fin (2 * m) → ZMod 2) → ZMod 2} :
    f ∈ gmmClass m k ↔ ∃ (φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2))
      (h : (Fin (m + k) → ZMod 2) → ZMod 2), f = evenMMForm hk φ h :=
  ⟨fun ⟨_, φ, h, hf⟩ ↦ ⟨φ, h, hf⟩, fun ⟨φ, h, hf⟩ ↦ ⟨hk, φ, h, hf⟩⟩

/-- Completed generalized Maiorana–McFarland class $\mathcal{GMM}_{m+k}^\#$. -/
def gmmCompletedClass (m k : ℕ) : Set ((Fin (2 * m) → ZMod 2) → ZMod 2) := eaClosure (gmmClass m k)

lemma gmmCompletedClass_def (m k : ℕ) : gmmCompletedClass m k = eaClosure (gmmClass m k) := rfl

lemma mem_gmmCompletedClass_iff_exists_isEAEquivalent {m k : ℕ}
    {f : (Fin (2 * m) → ZMod 2) → ZMod 2} :
    f ∈ gmmCompletedClass m k ↔ ∃ g ∈ gmmClass m k, IsEAEquivalent g f := Iff.rfl

end BlockDecompositionsAndClasses

/-! ### Derivatives, Walsh Spectrum, and Dillon–Carlet $\mathcal{M}$ / $\mathcal{GMM}$ Criteria -/

section DillonAndCarletCriteria

private lemma map_symm_map_linearEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] (e : V₁ ≃ₗ[ZMod 2] V₂) (U : Submodule (ZMod 2) V₁) :
    (U.map e.toLinearMap).map e.symm.toLinearMap = U := by ext x; simp

private lemma map_map_symm_linearEquiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂] (e : V₁ ≃ₗ[ZMod 2] V₂) (U : Submodule (ZMod 2) V₂) :
    (U.map e.symm.toLinearMap).map e.toLinearMap = U := by ext x; simp

/-- First-order directional derivative of `BooleanFunction.mmProdForm`. -/
theorem firstDeriv_mmProdForm {p q : ℕ} (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2))
    (h : (Fin q → ZMod 2) → ZMod 2) (a₁ x : Fin p → ZMod 2) (a₂ y : Fin q → ZMod 2) :
    firstDeriv (a₁, a₂) (mmProdForm φ h) (x, y) =
      dotProduct x (firstDeriv a₂ φ y) + dotProduct a₁ (φ (y + a₂)) + firstDeriv a₂ h y := by
  rw [firstDeriv_apply, Prod.mk_add_mk, mmProdForm_apply, mmProdForm_apply, firstDeriv_apply,
    firstDeriv_apply, add_dotProduct, dotProduct_add]; abel

/-- Second-order directional derivative of `BooleanFunction.mmProdForm`. -/
theorem secondDeriv_mmProdForm {p q : ℕ} (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2))
    (h : (Fin q → ZMod 2) → ZMod 2) (a₁ b₁ x : Fin p → ZMod 2) (a₂ b₂ y : Fin q → ZMod 2) :
    secondDeriv (a₁, a₂) (b₁, b₂) (mmProdForm φ h) (x, y) =
      dotProduct x (secondDeriv a₂ b₂ φ y) + dotProduct a₁ (firstDeriv b₂ φ (y + a₂)) +
        dotProduct b₁ (firstDeriv a₂ φ (y + b₂)) + secondDeriv a₂ b₂ h y := by
  rw [secondDeriv_def, show firstDeriv (b₁, b₂) (mmProdForm φ h) =
    fun xy ↦ dotProduct xy.1 (firstDeriv b₂ φ xy.2) + dotProduct b₁ (φ (xy.2 + b₂)) +
      firstDeriv b₂ h xy.2 from funext fun ⟨x', y'⟩ ↦ firstDeriv_mmProdForm φ h b₁ x' b₂ y',
    firstDeriv_apply, Prod.mk_add_mk]; dsimp only
  rw [secondDeriv_def, secondDeriv_def, firstDeriv_apply a₂ (firstDeriv b₂ φ) y,
    firstDeriv_apply a₂ φ (y + b₂), firstDeriv_apply a₂ (firstDeriv b₂ h) y,
    add_right_comm y a₂ b₂, add_dotProduct, dotProduct_add, dotProduct_add]; abel

/-- Second-order directional derivative of `BooleanFunction.mmForm` in block coordinates. -/
theorem secondDeriv_mmForm {p q : ℕ} (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2))
    (h : (Fin q → ZMod 2) → ZMod 2) (a₁ b₁ x : Fin p → ZMod 2) (a₂ b₂ y : Fin q → ZMod 2) :
    secondDeriv (blockSplitEquiv p q (a₁, a₂)) (blockSplitEquiv p q (b₁, b₂))
        (mmForm φ h) (blockSplitEquiv p q (x, y)) =
      dotProduct x (secondDeriv a₂ b₂ φ y) + dotProduct a₁ (firstDeriv b₂ φ (y + a₂)) +
        dotProduct b₁ (firstDeriv a₂ φ (y + b₂)) + secondDeriv a₂ b₂ h y := by
  rw [show mmForm φ h = fun z ↦ mmProdForm φ h ((blockSplitEquiv p q).symm z + 0) from
    funext fun _ ↦ by simp [mmForm_def],
    secondDeriv_comp_addMonoidHom_translate (mmProdForm φ h) (blockSplitEquiv p q).symm 0]
  simpa using secondDeriv_mmProdForm φ h a₁ b₁ x a₂ b₂ y

/-- Second-order directional derivative of `BooleanFunction.evenMMForm` in block coordinates. -/
theorem secondDeriv_evenMMForm {m k : ℕ} (hk : k ≤ m)
    (φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)) (h : (Fin (m + k) → ZMod 2) → ZMod 2)
    (a₁ b₁ x : Fin (m - k) → ZMod 2) (a₂ b₂ y : Fin (m + k) → ZMod 2) :
    secondDeriv (evenBlockEquiv m k hk (a₁, a₂)) (evenBlockEquiv m k hk (b₁, b₂))
        (evenMMForm hk φ h) (evenBlockEquiv m k hk (x, y)) =
      dotProduct x (secondDeriv a₂ b₂ φ y) + dotProduct a₁ (firstDeriv b₂ φ (y + a₂)) +
        dotProduct b₁ (firstDeriv a₂ φ (y + b₂)) + secondDeriv a₂ b₂ h y := by
  rw [show evenMMForm hk φ h = fun z ↦ mmProdForm φ h ((evenBlockEquiv m k hk).symm z + 0) from
    funext fun _ ↦ by simp [evenMMForm_def],
    secondDeriv_comp_addMonoidHom_translate (mmProdForm φ h) (evenBlockEquiv m k hk).symm 0]
  simpa using secondDeriv_mmProdForm φ h a₁ b₁ x a₂ b₂ y

/-- $\mathbb{F}_2^p \times \{0_q\}$ is an $\mathcal{M}$-subspace of
`BooleanFunction.mmProdForm`. -/
theorem isMSubspace_canonicalProdMSubspace_mmProdForm {p q : ℕ}
    (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2)) (h : (Fin q → ZMod 2) → ZMod 2) :
    IsMSubspace (mmProdForm φ h) (canonicalProdMSubspace p q) := by
  rw [isMSubspace_iff_apply]; rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb ⟨x, y⟩
  simp only [mem_canonicalProdMSubspace_iff] at ha hb; subst ha; subst hb
  simp [secondDeriv_mmProdForm]

/-- `BooleanFunction.canonicalMSubspace` is an $\mathcal{M}$-subspace of
`BooleanFunction.mmForm`. -/
theorem isMSubspace_canonicalMSubspace_mmForm {p q : ℕ}
    (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2)) (h : (Fin q → ZMod 2) → ZMod 2) :
    IsMSubspace (mmForm φ h) (canonicalMSubspace p q) := by
  rw [show mmForm φ h = fun z ↦ mmProdForm φ h ((blockSplitEquiv p q).symm z + 0) from
    funext fun _ ↦ by simp [mmForm_def], isMSubspace_comp_linearEquiv_translate_iff,
    canonicalMSubspace_def, map_symm_map_linearEquiv]
  exact isMSubspace_canonicalProdMSubspace_mmProdForm φ h

/-- `BooleanFunction.canonicalEvenMSubspace` is an $\mathcal{M}$-subspace of
`BooleanFunction.evenMMForm`. -/
theorem isMSubspace_canonicalEvenMSubspace_evenMMForm {m k : ℕ} (hk : k ≤ m)
    (φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)) (h : (Fin (m + k) → ZMod 2) → ZMod 2) :
    IsMSubspace (evenMMForm hk φ h) (canonicalEvenMSubspace m k hk) := by
  rw [show evenMMForm hk φ h = fun z ↦ mmProdForm φ h ((evenBlockEquiv m k hk).symm z + 0) from
    funext fun _ ↦ by simp [evenMMForm_def], isMSubspace_comp_linearEquiv_translate_iff,
    canonicalEvenMSubspace_def, map_symm_map_linearEquiv]
  exact isMSubspace_canonicalProdMSubspace_mmProdForm φ h

/-- `BooleanFunction.canonicalEqualMSubspace` is an $\mathcal{M}$-subspace of
`BooleanFunction.equalMMForm`. -/
theorem isMSubspace_canonicalEqualMSubspace_equalMMForm {m : ℕ}
    (π : (Fin m → ZMod 2) → (Fin m → ZMod 2)) (h : (Fin m → ZMod 2) → ZMod 2) :
    IsMSubspace (equalMMForm π h) (canonicalEqualMSubspace m) :=
  isMSubspace_canonicalEvenMSubspace_evenMMForm (Nat.zero_le m) π h

/-- Walsh–Hadamard transform of `BooleanFunction.mmForm`:
$W_f(\alpha, \beta) = 2^p \sum_{y \in \varphi^{-1}(\alpha)} (-1)^{h(y) + \beta \cdot y}$. -/
theorem walshHadamardInt_mmForm {p q : ℕ} (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2))
    (h : (Fin q → ZMod 2) → ZMod 2) (α : Fin p → ZMod 2) (β : Fin q → ZMod 2) :
    walshHadamardInt (mmForm φ h) (blockSplitEquiv p q (α, β)) =
      (2 : ℤ) ^ p *
        ∑ y ∈ Finset.univ.filter (fun y ↦ φ y = α), zmod2SignInt (h y + dotProduct β y) := by
  rw [walshHadamardInt_def, ← (blockSplitEquiv p q).toEquiv.sum_comp]
  change (∑ xy : (Fin p → ZMod 2) × (Fin q → ZMod 2),
      zmod2SignInt (mmForm φ h (blockSplitEquiv p q xy) +
        dotProduct (blockSplitEquiv p q (α, β)) (blockSplitEquiv p q xy))) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hinner : (∑ x : Fin p → ZMod 2, zmod2SignInt (mmForm φ h (blockSplitEquiv p q (x, y)) +
      dotProduct (blockSplitEquiv p q (α, β)) (blockSplitEquiv p q (x, y)))) =
        zmod2SignInt (h y + dotProduct β y) *
          ∑ x : Fin p → ZMod 2, zmod2SignInt (dotProduct (φ y + α) x) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mmForm_blockSplitEquiv, dotProduct_blockSplitEquiv, ← zmod2SignInt_add]
    congr 1; rw [add_dotProduct, dotProduct_comm x (φ y)]; ring
  rw [hinner, sum_zmod2SignInt_dotProduct]
  by_cases hφ : φ y = α
  · rw [ite_eq_left (by rw [hφ, add_self_zmod2]), ite_eq_left hφ, mul_comm]
  · rw [ite_eq_right (fun h0 ↦ hφ (eq_of_add_eq_zero_zmod2 h0)), ite_eq_right hφ, mul_zero,
      mul_zero]

/-- Walsh–Hadamard transform of `BooleanFunction.evenMMForm` in $(m - k, m + k)$ coordinates. -/
theorem walshHadamardInt_evenMMForm {m k : ℕ} (hk : k ≤ m)
    (φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)) (h : (Fin (m + k) → ZMod 2) → ZMod 2)
    (α : Fin (m - k) → ZMod 2) (β : Fin (m + k) → ZMod 2) :
    walshHadamardInt (evenMMForm hk φ h) (evenBlockEquiv m k hk (α, β)) =
      (2 : ℤ) ^ (m - k) *
        ∑ y ∈ Finset.univ.filter (fun y ↦ φ y = α), zmod2SignInt (h y + dotProduct β y) := by
  have hcast : 2 * m = (m - k) + (m + k) := by omega
  rw [show evenMMForm hk φ h = fun z ↦ mmForm φ h (finCastLinearEquiv hcast z) from
    funext fun _ ↦ by simp [evenMMForm_def, evenBlockEquiv_def, mmForm_def],
    walshHadamardInt_comp_finCastLinearEquiv,
    show finCastLinearEquiv hcast (evenBlockEquiv m k hk (α, β)) =
      blockSplitEquiv (m - k) (m + k) (α, β) from funext fun _ ↦ by simp [evenBlockEquiv_def],
    walshHadamardInt_mmForm]

/-- Walsh–Hadamard transform of `BooleanFunction.equalMMForm` in $(m, m)$ coordinates. -/
theorem walshHadamardInt_equalMMForm {m : ℕ} (π : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (h : (Fin m → ZMod 2) → ZMod 2) (α β : Fin m → ZMod 2) :
    walshHadamardInt (equalMMForm π h) (equalBlockEquiv m (α, β)) =
      (2 : ℤ) ^ m *
        ∑ y ∈ Finset.univ.filter (fun y ↦ π y = α), zmod2SignInt (h y + dotProduct β y) :=
  walshHadamardInt_evenMMForm (Nat.zero_le m) π h α β

private lemma walshHadamardInt_equalMMForm_of_bijective {m : ℕ}
    {π : (Fin m → ZMod 2) → (Fin m → ZMod 2)} (hπ : Function.Bijective π)
    (h : (Fin m → ZMod 2) → ZMod 2) (α β : Fin m → ZMod 2) :
    walshHadamardInt (equalMMForm π h) (equalBlockEquiv m (α, β)) =
      (2 : ℤ) ^ m * zmod2SignInt (dotProduct β ((Equiv.ofBijective π hπ).symm α) +
        h ((Equiv.ofBijective π hπ).symm α)) := by
  rw [walshHadamardInt_equalMMForm, show Finset.univ.filter (fun y ↦ π y = α) =
    {(Equiv.ofBijective π hπ).symm α} by
      ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hy ↦ (Equiv.ofBijective π hπ).eq_symm_apply.mpr hy,
        fun hy ↦ by subst hy; exact (Equiv.ofBijective π hπ).apply_symm_apply α⟩,
    Finset.sum_singleton, add_comm]

/-- A Maiorana–McFarland function $f(x, y) = x \cdot \pi(y) + h(y)$ on
$\mathbb{F}_2^m \times \mathbb{F}_2^m$ is bent if and only if $\pi$ is bijective. -/
theorem isBentZMod2_equalMMForm_iff {m : ℕ} (π : (Fin m → ZMod 2) → (Fin m → ZMod 2))
    (h : (Fin m → ZMod 2) → ZMod 2) :
    IsBentZMod2 (equalMMForm π h) ↔ Function.Bijective π := by
  refine ⟨fun hf ↦ Finite.surjective_iff_bijective.mp fun α ↦ ?_, fun hπ ω ↦ ?_⟩
  · by_contra! hno
    have hempty : Finset.univ.filter (fun y ↦ π y = α) = ∅ := by ext y; simp [hno y]
    have hsq := hf (equalBlockEquiv m (α, 0))
    rw [walshHadamardInt_equalMMForm, hempty, Finset.sum_empty, mul_zero,
      zero_pow (by decide : 2 ≠ 0)] at hsq
    exact (by positivity : (0 : ℤ) < (2 : ℤ) ^ (2 * m)).ne hsq
  · conv_lhs => rw [← (equalBlockEquiv m).apply_symm_apply ω]
    rw [walshHadamardInt_equalMMForm_of_bijective hπ h, mul_pow, zmod2SignInt_sq, mul_one,
      ← pow_mul, mul_comm]

/-- Whenever $\pi$ is bijective, `BooleanFunction.equalMMForm` belongs to `mmClass`. -/
theorem equalMMForm_mem_mmClass {m : ℕ} {π : (Fin m → ZMod 2) → (Fin m → ZMod 2)}
    (hπ : Function.Bijective π) (h : (Fin m → ZMod 2) → ZMod 2) :
    equalMMForm π h ∈ mmClass m := ⟨π, h, hπ, rfl⟩

/-- Explicit formula for the bent dual of `BooleanFunction.equalMMForm` when $\pi$ is bijective:
$f^*(\alpha, \beta) = \beta \cdot \pi^{-1}(\alpha) + h(\pi^{-1}(\alpha))$. -/
theorem bentDualZMod2_equalMMForm {m : ℕ} {π : (Fin m → ZMod 2) → (Fin m → ZMod 2)}
    (hπ : Function.Bijective π) (h : (Fin m → ZMod 2) → ZMod 2) (α β : Fin m → ZMod 2) :
    bentDualZMod2 (equalMMForm π h) (equalBlockEquiv m (α, β)) =
      dotProduct β ((Equiv.ofBijective π hπ).symm α) +
        h ((Equiv.ofBijective π hπ).symm α) := by
  let g : (Fin (2 * m) → ZMod 2) → ZMod 2 := fun ω ↦
    let αβ := (equalBlockEquiv m).symm ω
    dotProduct αβ.2 ((Equiv.ofBijective π hπ).symm αβ.1) + h ((Equiv.ofBijective π hπ).symm αβ.1)
  have hg : g = bentDualZMod2 (equalMMForm π h) := by
    refine eq_bentDualZMod2_of_walshHadamardInt_eq fun ω ↦ ?_
    conv_lhs => rw [← (equalBlockEquiv m).apply_symm_apply ω]
    exact walshHadamardInt_equalMMForm_of_bijective hπ h _ _
  simpa [g] using congr_fun hg.symm (equalBlockEquiv m (α, β))

/-- Uniqueness of the mappings $\varphi$ and $h$ in `BooleanFunction.mmProdForm`. -/
theorem mmProdForm_eq_iff {p q : ℕ} {φ₁ φ₂ : (Fin q → ZMod 2) → (Fin p → ZMod 2)}
    {h₁ h₂ : (Fin q → ZMod 2) → ZMod 2} :
    mmProdForm φ₁ h₁ = mmProdForm φ₂ h₂ ↔ φ₁ = φ₂ ∧ h₁ = h₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have hh : h₁ = h₂ := funext fun y ↦ by simpa using congr_fun heq (0, y)
  subst hh; refine ⟨funext fun y ↦ funext fun i ↦ ?_, rfl⟩
  have hi := congr_fun heq (Pi.single i 1, y)
  simp only [mmProdForm_apply, single_dotProduct, one_mul] at hi
  simpa [add_assoc, add_self_zmod2] using congrArg (· + h₁ y) hi

/-- A Boolean function on $\mathbb{F}_2^p \times \mathbb{F}_2^q$ admits
$\mathbb{F}_2^p \times \{0_q\}$ as an $\mathcal{M}$-subspace if and only if it is of the form
`BooleanFunction.mmProdForm`. -/
theorem isMSubspace_canonicalProdMSubspace_iff_exists_mmProdForm {p q : ℕ}
    (f : ((Fin p → ZMod 2) × (Fin q → ZMod 2)) → ZMod 2) :
    IsMSubspace f (canonicalProdMSubspace p q) ↔
      ∃ (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2)) (h : (Fin q → ZMod 2) → ZMod 2),
        f = mmProdForm φ h := by
  refine ⟨fun hf ↦ ?_, fun ⟨φ, h, hf⟩ ↦ hf ▸ isMSubspace_canonicalProdMSubspace_mmProdForm φ h⟩
  refine ⟨fun y i ↦ f (Pi.single i 1, y) + f (0, y), fun y ↦ f (0, y), funext fun ⟨x, y⟩ ↦ ?_⟩
  have hslice : ∀ a₁ b₁ : Fin p → ZMod 2, secondDeriv a₁ b₁ (fun x' ↦ f (x', y)) = 0 := by
    intro a₁ b₁; ext x'
    simpa [secondDeriv_apply] using
      isMSubspace_iff_apply.mp hf (a₁, 0) (by simp) (b₁, 0) (by simp) (x', y)
  obtain ⟨L, hL⟩ := (forall_secondDeriv_eq_zero_iff_exists_linearMap (fun x' ↦ f (x', y))).mp hslice
  have hφ : (fun i ↦ f (Pi.single i 1, y) + f (0, y)) = (dotProductDualEquiv p).symm L := by
    ext i; rw [dotProductDualEquiv_symm_apply]
    exact (linearMap_eq_of_forall_eq_add_apply_zero hL (Pi.single i 1)).symm
  rw [mmProdForm_apply, hφ, dotProduct_comm, ← dotProductDualEquiv_apply,
    LinearEquiv.apply_symm_apply, hL x]

private lemma isMSubspace_canonicalMSubspace_iff_exists_mmForm {p q : ℕ}
    (f : (Fin (p + q) → ZMod 2) → ZMod 2) :
    IsMSubspace f (canonicalMSubspace p q) ↔
      ∃ (φ : (Fin q → ZMod 2) → (Fin p → ZMod 2)) (h : (Fin q → ZMod 2) → ZMod 2),
        f = mmForm φ h := by
  have htr := isMSubspace_comp_linearEquiv_translate_iff f (blockSplitEquiv p q) 0
    (canonicalProdMSubspace p q)
  simp only [add_zero, ← canonicalMSubspace_def] at htr
  rw [← htr, isMSubspace_canonicalProdMSubspace_iff_exists_mmProdForm]
  refine ⟨fun ⟨φ, h, hg⟩ ↦ ⟨φ, h, funext fun z ↦ ?_⟩, fun ⟨φ, h, hf⟩ ↦ ⟨φ, h, ?_⟩⟩
  · simpa [mmForm_def] using congr_fun hg ((blockSplitEquiv p q).symm z)
  · subst hf; ext ⟨x, y⟩; simp

/-- Carlet's canonical $\mathcal{M}$-subspace criterion for $\mathcal{GMM}_{m+k}$ ($k \le m$):
$f \in \mathcal{GMM}_{m+k}$ if and only if $\mathbb{F}_2^{m-k} \times \{0_{m+k}\}$ is an
$\mathcal{M}$-subspace of $f$. -/
theorem mem_gmmClass_iff_isMSubspace_canonicalEvenMSubspace {m k : ℕ} (hk : k ≤ m)
    (f : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    f ∈ gmmClass m k ↔ IsMSubspace f (canonicalEvenMSubspace m k hk) := by
  have htr := isMSubspace_comp_linearEquiv_translate_iff f (evenBlockEquiv m k hk) 0
    (canonicalProdMSubspace (m - k) (m + k))
  simp only [add_zero, ← canonicalEvenMSubspace_def] at htr
  rw [mem_gmmClass_iff hk, ← htr, isMSubspace_canonicalProdMSubspace_iff_exists_mmProdForm]
  refine ⟨fun ⟨φ, h, hf⟩ ↦ ⟨φ, h, ?_⟩, fun ⟨φ, h, hg⟩ ↦ ⟨φ, h, funext fun z ↦ ?_⟩⟩
  · subst hf; ext ⟨x, y⟩; simp
  · simpa [evenMMForm_def] using congr_fun hg ((evenBlockEquiv m k hk).symm z)

private lemma exists_subspace_le_of_le_finrank {n d : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (hd : d ≤ Module.finrank (ZMod 2) V) :
    ∃ W : Submodule (ZMod 2) (Fin n → ZMod 2), W ≤ V ∧ Module.finrank (ZMod 2) W = d := by
  let b := Module.finBasis (ZMod 2) V
  let v : Fin d → (Fin n → ZMod 2) := fun i ↦ (b (Fin.castLE hd i) : Fin n → ZMod 2)
  have hli : LinearIndependent (ZMod 2) v :=
    (b.linearIndependent.comp (Fin.castLE hd) (Fin.castLE_injective hd)).map'
      V.subtype V.ker_subtype
  refine ⟨Submodule.span (ZMod 2) (Set.range v), Submodule.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (b (Fin.castLE hd i)).property
  · rw [finrank_span_eq_card hli, Fintype.card_fin]

private lemma exists_linearEquiv_map_eq_of_finrank_eq {n : ℕ}
    (U V : Submodule (ZMod 2) (Fin n → ZMod 2))
    (hdim : Module.finrank (ZMod 2) U = Module.finrank (ZMod 2) V) :
    ∃ B : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2), U.map B.toLinearMap = V := by
  obtain ⟨U', hU'⟩ := U.exists_isCompl; obtain ⟨V', hV'⟩ := V.exists_isCompl
  have hsumU := Submodule.finrank_add_eq_of_isCompl hU'
  have hsumV := Submodule.finrank_add_eq_of_isCompl hV'
  let e₁ : U ≃ₗ[ZMod 2] V := LinearEquiv.ofFinrankEq U V hdim
  let e₂ : U' ≃ₗ[ZMod 2] V' := LinearEquiv.ofFinrankEq U' V' (by omega)
  let pU := Submodule.prodEquivOfIsCompl U U' hU'
  let pV := Submodule.prodEquivOfIsCompl V V' hV'
  let B := pU.symm.trans ((e₁.prodCongr e₂).trans pV)
  have hB : ∀ u : U, B u.val = (e₁ u).val := fun u ↦ by
    have hsymm : pU.symm u.val = (u, 0) := pU.symm_apply_eq.mpr (by simp [pU])
    simp [B, hsymm, pV]
  refine ⟨B, ?_⟩; ext y; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
  refine ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hB ⟨x, hx⟩ ▸ (e₁ ⟨x, hx⟩).property,
    fun hy ↦ ⟨(e₁.symm ⟨y, hy⟩).val, (e₁.symm ⟨y, hy⟩).property, ?_⟩⟩
  rw [hB (e₁.symm ⟨y, hy⟩), LinearEquiv.apply_symm_apply]

/-- Carlet's $\mathcal{M}$-subspace criterion for $\mathcal{GMM}_{m+k}^\#$ ($k \le m$):
$f \in \mathcal{GMM}_{m+k}^\#$ if and only if $f$ admits an $(m - k)$-dimensional
$\mathcal{M}$-subspace. -/
theorem mem_gmmCompletedClass_iff_exists_isMSubspace_finrank_eq {m k : ℕ} (hk : k ≤ m)
    (f : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    f ∈ gmmCompletedClass m k ↔
      ∃ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = m - k ∧ IsMSubspace f V := by
  let E := canonicalEvenMSubspace m k hk
  constructor
  · rintro ⟨g, hg, A, u, c, d, hf⟩
    refine ⟨E.map A.symm.toLinearMap,
      by rw [LinearEquiv.finrank_map_eq, finrank_canonicalEvenMSubspace], ?_⟩
    rw [funext hf, isMSubspace_comp_linearEquiv_add_iff, map_map_symm_linearEquiv A E]
    exact (mem_gmmClass_iff_isMSubspace_canonicalEvenMSubspace hk g).mp hg
  · rintro ⟨V, hdim, hV⟩
    obtain ⟨B, hBE⟩ := exists_linearEquiv_map_eq_of_finrank_eq E V
      (by rw [finrank_canonicalEvenMSubspace, hdim])
    refine ⟨fun z ↦ f (B z), ?_, B.symm, 0, 0, 0, fun z ↦ by simp⟩
    rw [mem_gmmClass_iff_isMSubspace_canonicalEvenMSubspace hk,
      show (fun z ↦ f (B z)) = fun z ↦ f (B z + 0) from funext fun _ ↦ by simp,
      isMSubspace_comp_linearEquiv_translate_iff, hBE]
    exact hV

/-- Equivalent at-least-$(m - k)$-dimensional formulation of Carlet's $\mathcal{GMM}_{m+k}^\#$
criterion ($k \le m$). -/
theorem mem_gmmCompletedClass_iff_exists_isMSubspace_le_finrank {m k : ℕ} (hk : k ≤ m)
    (f : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    f ∈ gmmCompletedClass m k ↔
      ∃ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        m - k ≤ Module.finrank (ZMod 2) V ∧ IsMSubspace f V := by
  rw [mem_gmmCompletedClass_iff_exists_isMSubspace_finrank_eq hk]
  refine ⟨fun ⟨V, hdim, hV⟩ ↦ ⟨V, hdim.ge, hV⟩, fun ⟨V, hle, hV⟩ ↦ ?_⟩
  obtain ⟨W, hWV, hWdim⟩ := exists_subspace_le_of_le_finrank V hle
  exact ⟨W, hWdim, hV.mono hWV⟩

/-- Monotonicity of the strict $\mathcal{GMM}$ hierarchy for $k_1 \le k_2 \le m$. -/
theorem gmmClass_mono {m k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ m) :
    gmmClass m k₁ ⊆ gmmClass m k₂ := fun f hf ↦ by
  rw [mem_gmmClass_iff_isMSubspace_canonicalEvenMSubspace (hk₁₂.trans hk₂)] at hf
  rw [mem_gmmClass_iff_isMSubspace_canonicalEvenMSubspace hk₂]
  refine hf.mono fun z hz ↦ ?_
  rw [mem_canonicalEvenMSubspace_iff_forall_ge] at hz ⊢
  exact fun i hi ↦ hz i (by omega)

/-- Monotonicity of the completed $\mathcal{GMM}^\#$ hierarchy for $k_1 \le k_2 \le m$. -/
theorem gmmCompletedClass_mono {m k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ m) :
    gmmCompletedClass m k₁ ⊆ gmmCompletedClass m k₂ :=
  fun _ ⟨g, hg, hEA⟩ ↦ ⟨g, gmmClass_mono hk₁₂ hk₂ hg, hEA⟩

/-- Every strict Maiorana–McFarland function belongs to $\mathcal{GMM}_m$. -/
theorem mmClass_subset_gmmClass_zero (m : ℕ) : mmClass m ⊆ gmmClass m 0 :=
  fun _ ⟨π, h, _, hf⟩ ↦ ⟨Nat.zero_le m, π, h, hf⟩

/-- Every completed Maiorana–McFarland function belongs to $\mathcal{GMM}_m^\#$. -/
theorem mmCompletedClass_subset_gmmCompletedClass_zero (m : ℕ) :
    mmCompletedClass m ⊆ gmmCompletedClass m 0 :=
  fun _ ⟨g, hg, hEA⟩ ↦ ⟨g, mmClass_subset_gmmClass_zero m hg, hEA⟩

/-- For $m \ge 1$, $\mathcal{GMM}_{2m-1}$ equals all Boolean functions on $\mathbb{F}_2^{2m}$. -/
theorem gmmClass_sub_one_eq_univ {m : ℕ} (hm : 1 ≤ m) : gmmClass m (m - 1) = Set.univ := by
  ext f; simp only [Set.mem_univ, iff_true,
    mem_gmmClass_iff_isMSubspace_canonicalEvenMSubspace (by omega : m - 1 ≤ m)]
  exact isMSubspace_of_finrank_le_one f _ (by rw [finrank_canonicalEvenMSubspace]; omega)

/-- For $m \ge 1$, $\mathcal{GMM}_{2m-1}^\#$ equals all Boolean functions on $\mathbb{F}_2^{2m}$. -/
theorem gmmCompletedClass_sub_one_eq_univ {m : ℕ} (hm : 1 ≤ m) :
    gmmCompletedClass m (m - 1) = Set.univ :=
  Set.eq_univ_of_subset (subset_eaClosure _) (gmmClass_sub_one_eq_univ hm)

/-- Every $\mathcal{M}$-subspace $V$ of a bent function $f : \mathbb{F}_2^{2m} \to \mathbb{F}_2$
satisfies $\mathrm{dim}_{\mathbb{F}_2}(V) \le m$. -/
theorem finrank_le_of_isBentZMod2_of_isMSubspace {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2}
    {V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)} (hf : IsBentZMod2 f) (hV : IsMSubspace f V) :
    Module.finrank (ZMod 2) V ≤ m := by
  by_contra! hgt
  have htop : Module.finrank (ZMod 2) V ≤ 2 * m := by
    simpa [Module.finrank_fin_fun] using V.finrank_le
  obtain ⟨W, hWV, hWdim⟩ := exists_subspace_le_of_le_finrank V (Nat.succ_le_of_lt hgt)
  let d := m + 1; let q := m - 1; have hcast : d + q = 2 * m := by omega
  let E := (canonicalMSubspace d q).map (finCastLinearEquiv hcast).toLinearMap
  obtain ⟨B, hBE⟩ := exists_linearEquiv_map_eq_of_finrank_eq E W
    (by rw [LinearEquiv.finrank_map_eq, finrank_canonicalMSubspace, hWdim])
  let C := (finCastLinearEquiv hcast).trans B
  let g : (Fin (d + q) → ZMod 2) → ZMod 2 := fun z ↦ f (C z)
  have hgM : IsMSubspace g (canonicalMSubspace d q) := by
    rw [show g = fun z ↦ f (C z + 0) from funext fun _ ↦ by simp [g],
      isMSubspace_comp_linearEquiv_translate_iff,
      show (canonicalMSubspace d q).map C.toLinearMap = W by rw [← hBE]; ext x; simp [C, E]]
    exact hV.mono hWV
  obtain ⟨φ, h, hg_eq⟩ := (isMSubspace_canonicalMSubspace_iff_exists_mmForm g).mp hgM
  have hgBent : IsBentZMod2 (mmForm φ h) := by
    rw [← hg_eq]
    have hEA : IsEAEquivalent f (fun z ↦ f (B z)) := ⟨B, 0, 0, 0, fun _ ↦ by simp⟩
    exact (isBentZMod2_comp_finCastLinearEquiv_iff hcast (fun z ↦ f (B z))).mpr
      (hEA.isBentZMod2_iff.mp hf)
  have hnot_surj : ¬ Function.Surjective φ := fun hsurj ↦ by
    have hcard := Fintype.card_le_of_surjective φ hsurj
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
    have hlt : 2 ^ q < 2 ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  obtain ⟨α, hα⟩ : ∃ α : Fin d → ZMod 2, ∀ y : Fin q → ZMod 2, φ y ≠ α := by
    by_contra! hall; exact hnot_surj hall
  have hempty : Finset.univ.filter (fun y ↦ φ y = α) = ∅ := by ext y; simp [hα y]
  have hsq := hgBent (blockSplitEquiv d q (α, 0))
  rw [walshHadamardInt_mmForm, hempty, Finset.sum_empty, mul_zero,
    zero_pow (by decide : 2 ≠ 0)] at hsq
  exact (by positivity : (0 : ℤ) < (2 : ℤ) ^ (d + q)).ne hsq

/-- Every Boolean function in `BooleanFunction.mmClass` is bent. -/
theorem isBentZMod2_of_mem_mmClass {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : f ∈ mmClass m) : IsBentZMod2 f := by
  obtain ⟨π, h, hπ, rfl⟩ := hf; exact (isBentZMod2_equalMMForm_iff π h).mpr hπ

/-- Every Boolean function in `BooleanFunction.mmCompletedClass` ($\mathcal{M}^\#$) is bent. -/
theorem isBentZMod2_of_mem_mmCompletedClass {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf : f ∈ mmCompletedClass m) : IsBentZMod2 f := by
  obtain ⟨g, hg, hEA⟩ := hf; exact hEA.isBentZMod2_iff.mp (isBentZMod2_of_mem_mmClass hg)

/-- Dillon's $\mathcal{M}$-subspace criterion for $\mathcal{M}^\#$: $f \in \mathcal{M}^\#$ if and
only if $f$ is bent and admits an $m$-dimensional $\mathcal{M}$-subspace. -/
theorem mem_mmCompletedClass_iff {m : ℕ} {f : (Fin (2 * m) → ZMod 2) → ZMod 2} :
    f ∈ mmCompletedClass m ↔
      IsBentZMod2 f ∧ ∃ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = m ∧ IsMSubspace f V := by
  refine ⟨fun hf ↦ ⟨isBentZMod2_of_mem_mmCompletedClass hf, ?_⟩, ?_⟩
  · simpa using (mem_gmmCompletedClass_iff_exists_isMSubspace_finrank_eq (Nat.zero_le m) f).mp
      (mmCompletedClass_subset_gmmCompletedClass_zero m hf)
  · rintro ⟨hf, V, hdim, hV⟩
    obtain ⟨f₀, hf₀, hEA⟩ :=
      (mem_gmmCompletedClass_iff_exists_isMSubspace_finrank_eq (Nat.zero_le m) f).mpr
        ⟨V, by simpa using hdim, hV⟩
    obtain ⟨π, h, rfl⟩ := (mem_gmmClass_iff (Nat.zero_le m)).mp hf₀
    exact ⟨equalMMForm π h, ⟨π, h,
      (isBentZMod2_equalMMForm_iff π h).mp (hEA.isBentZMod2_iff.mpr hf), rfl⟩, hEA⟩

end DillonAndCarletCriteria

/-! ### Properties $(P_1^*)$ and $(P_1)$, Canonical $\mathcal{M}$-Subspaces, and Nyberg Inversion -/

section PropP1AndNyberg

/-- Second-derivative non-vanishing property $(P_1^*)$: $D_v D_w \varphi \ne 0$ for every
$\mathbb{F}_2$-linearly independent pair $(v, w)$. -/
def HasPropP1Star {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W]
    (φ : V → W) : Prop := ∀ v w : V, LinearIndependent (ZMod 2) ![v, w] → secondDeriv v w φ ≠ 0

lemma hasPropP1Star_def {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup W]
    (φ : V → W) :
    HasPropP1Star φ = (∀ v w : V, LinearIndependent (ZMod 2) ![v, w] → secondDeriv v w φ ≠ 0) := rfl

@[simp, grind =] lemma hasPropP1Star_iff {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] {φ : V → W} :
    HasPropP1Star φ ↔ ∀ v w : V, LinearIndependent (ZMod 2) ![v, w] → secondDeriv v w φ ≠ 0 :=
  Iff.rfl

/-- Property $(P_1)$ on $\mathbb{F}_2^m$, specializing `BooleanFunction.HasPropP1Star` to
self-mappings $\pi : \mathbb{F}_2^m \to \mathbb{F}_2^m$. -/
def HasPropP1 {m : ℕ} (π : (Fin m → ZMod 2) → (Fin m → ZMod 2)) : Prop := HasPropP1Star π

lemma hasPropP1_def {m : ℕ} (π : (Fin m → ZMod 2) → (Fin m → ZMod 2)) :
    HasPropP1 π = HasPropP1Star π := rfl

@[simp, grind =] lemma hasPropP1_iff {m : ℕ} {π : (Fin m → ZMod 2) → (Fin m → ZMod 2)} :
    HasPropP1 π ↔
      ∀ v w : Fin m → ZMod 2, LinearIndependent (ZMod 2) ![v, w] → secondDeriv v w π ≠ 0 := Iff.rfl

/-- Pairwise non-zero and distinctness characterization of `BooleanFunction.HasPropP1Star`. -/
theorem hasPropP1Star_iff_forall_ne {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] {φ : V → W} :
    HasPropP1Star φ ↔ ∀ v w : V, v ≠ 0 → w ≠ 0 → v ≠ w → secondDeriv v w φ ≠ 0 := by
  simp only [hasPropP1Star_iff, linearIndependent_pair_zmod2_iff, and_imp]

/-- Pairwise non-zero and distinctness characterization of `BooleanFunction.HasPropP1`. -/
theorem hasPropP1_iff_forall_ne {m : ℕ} {π : (Fin m → ZMod 2) → (Fin m → ZMod 2)} :
    HasPropP1 π ↔ ∀ v w : Fin m → ZMod 2, v ≠ 0 → w ≠ 0 → v ≠ w → secondDeriv v w π ≠ 0 :=
  hasPropP1Star_iff_forall_ne

/-- Right-composition with an $\mathbb{F}_2$-linear equivalence preserves `HasPropP1Star`. -/
theorem HasPropP1Star.comp_linearEquiv {V V' W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup V'] [Module (ZMod 2) V'] [AddCommGroup W] {φ : V → W} (hφ : HasPropP1Star φ)
    (e : V' ≃ₗ[ZMod 2] V) : HasPropP1Star (fun x ↦ φ (e x)) := by
  rw [hasPropP1Star_iff_forall_ne] at hφ ⊢; intro v w hv hw hvw hzero
  refine hφ (e v) (e w) (fun h ↦ hv (e.injective (by simpa using h)))
    (fun h ↦ hw (e.injective (by simpa using h))) (fun h ↦ hvw (e.injective h)) ?_
  ext y; have hz := congr_fun hzero (e.symm y)
  rw [show (fun x ↦ φ (e x)) = fun x ↦ φ (e x + 0) from funext fun _ ↦ by simp,
    secondDeriv_comp_addMonoidHom_translate φ e 0] at hz
  simpa using hz

/-- Left-composition with an $\mathbb{F}_2$-linear equivalence preserves `HasPropP1Star`. -/
theorem HasPropP1Star.linearEquiv_comp {V W W' : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup W'] [Module (ZMod 2) W'] {φ : V → W}
    (hφ : HasPropP1Star φ) (e : W ≃ₗ[ZMod 2] W') : HasPropP1Star (fun x ↦ e (φ x)) := by
  rw [hasPropP1Star_iff_forall_ne] at hφ ⊢; intro v w hv hw hvw hzero
  refine hφ v w hv hw hvw ?_; ext x; have hz := congr_fun hzero x; rw [secondDeriv_apply] at hz
  exact e.injective (by simpa [secondDeriv_apply, map_add] using hz)

/-- For $p \ge 2$, every mapping $\varphi : \mathbb{F}_2^p \to \mathbb{F}_2^q$ satisfying $(P_1^*)$
has no nonzero linear structures ($L^{(\varphi)} = \{0_p\}$). -/
theorem hasNoNonzeroLinearStructures_of_hasPropP1Star {p q : ℕ} (hp : 2 ≤ p)
    {φ : (Fin p → ZMod 2) → (Fin q → ZMod 2)} (hφ : HasPropP1Star φ) :
    HasNoNonzeroLinearStructures φ := by
  rw [hasNoNonzeroLinearStructures_iff]; intro v hv hconst
  let e₀ : Fin p → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  let e₁ : Fin p → ZMod 2 := Pi.single ⟨1, by omega⟩ 1
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_fun h ⟨0, by omega⟩
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congr_fun h ⟨1, by omega⟩
  have he₀₁ : e₀ ≠ e₁ := fun h ↦ by
    have h0 := congr_fun h ⟨0, by omega⟩; simp [e₀, e₁, Fin.ext_iff] at h0
  let w : Fin p → ZMod 2 := if v = e₀ then e₁ else e₀
  have hw : w ≠ 0 := by dsimp only [w]; split_ifs <;> assumption
  have hvw : v ≠ w := by
    dsimp only [w]; by_cases hve : v = e₀
    · rw [ite_eq_left hve, hve]; exact he₀₁
    · rw [ite_eq_right hve]; exact hve
  have hmem : v ∈ constDerivSubspace φ := hconst
  have hzero : secondDeriv v w φ = 0 := by
    rw [secondDeriv_comm]
    exact (mem_constDerivSubspace_iff_forall_secondDeriv_eq_zero φ v).mp hmem w
  exact hasPropP1Star_iff_forall_ne.mp hφ v w hv hw hvw hzero

private lemma finrank_map_snd_le_one_of_hasPropP1Star {p q : ℕ}
    {φ : (Fin q → ZMod 2) → (Fin p → ZMod 2)} (hφ : HasPropP1Star φ)
    (h : (Fin q → ZMod 2) → ZMod 2)
    {W : Submodule (ZMod 2) ((Fin p → ZMod 2) × (Fin q → ZMod 2))}
    (hW : IsMSubspace (mmProdForm φ h) W) :
    Module.finrank (ZMod 2)
      (W.map (LinearMap.snd (ZMod 2) (Fin p → ZMod 2) (Fin q → ZMod 2))) ≤ 1 := by
  set pr₂ := LinearMap.snd (ZMod 2) (Fin p → ZMod 2) (Fin q → ZMod 2)
  by_contra! hgt
  let b := Module.finBasis (ZMod 2) (W.map pr₂)
  let u₀ := b ⟨0, by omega⟩; let u₁ := b ⟨1, by omega⟩
  have hli_sub : LinearIndependent (ZMod 2) ![u₀, u₁] := by
    convert b.linearIndependent.comp ![⟨0, by omega⟩, ⟨1, by omega⟩]
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff]) using 1
    ext i; fin_cases i <;> rfl
  have hli : LinearIndependent (ZMod 2) ![u₀.val, u₁.val] := by
    convert hli_sub.map' (W.map pr₂).subtype (W.map pr₂).ker_subtype using 1
    ext i; fin_cases i <;> rfl
  obtain ⟨⟨a₁, a₂⟩, haW, ha₂⟩ := u₀.property; obtain ⟨⟨b₁, b₂⟩, hbW, hb₂⟩ := u₁.property
  change a₂ = u₀.val at ha₂; change b₂ = u₁.val at hb₂; rw [← ha₂, ← hb₂] at hli
  refine hφ a₂ b₂ hli ?_; ext y i
  have hxy := isMSubspace_iff_apply.mp hW (a₁, a₂) haW (b₁, b₂) hbW (Pi.single i 1, y)
  have h0y := isMSubspace_iff_apply.mp hW (a₁, a₂) haW (b₁, b₂) hbW (0, y)
  rw [secondDeriv_mmProdForm, single_dotProduct, one_mul, add_assoc, add_assoc] at hxy
  rw [secondDeriv_mmProdForm, zero_dotProduct, zero_add, add_assoc] at h0y
  simpa [h0y] using hxy

private lemma finrank_map_snd_add_finrank_comap_inl {p q : ℕ}
    (W : Submodule (ZMod 2) ((Fin p → ZMod 2) × (Fin q → ZMod 2))) :
    Module.finrank (ZMod 2)
        (W.map (LinearMap.snd (ZMod 2) (Fin p → ZMod 2) (Fin q → ZMod 2))) +
      Module.finrank (ZMod 2)
        (W.comap (LinearMap.inl (ZMod 2) (Fin p → ZMod 2) (Fin q → ZMod 2))) =
      Module.finrank (ZMod 2) W := by
  let f₂ := (LinearMap.snd (ZMod 2) (Fin p → ZMod 2) (Fin q → ZMod 2)).domRestrict W
  have hrng : LinearMap.range f₂ =
      W.map (LinearMap.snd (ZMod 2) (Fin p → ZMod 2) (Fin q → ZMod 2)) := by ext y; simp [f₂]
  let eKer : LinearMap.ker f₂ ≃ₗ[ZMod 2]
      W.comap (LinearMap.inl (ZMod 2) (Fin p → ZMod 2) (Fin q → ZMod 2)) :=
    { toFun := fun u ↦ ⟨u.val.val.1, by
        have h0 : u.val.val.2 = 0 := u.property
        change (u.val.val.1, (0 : Fin q → ZMod 2)) ∈ W; rw [← h0]; exact u.val.property⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ ⟨⟨(x.val, 0), x.property⟩, rfl⟩
      left_inv := fun ⟨⟨⟨_, y⟩, _⟩, hy⟩ ↦ by change y = 0 at hy; subst hy; rfl
      right_inv := fun _ ↦ rfl }
  rw [← hrng, ← eKer.finrank_eq]; exact LinearMap.finrank_range_add_finrank_ker f₂

private lemma isMSubspace_mmProdForm_map_symm_iff {m k : ℕ} (hk : k ≤ m)
    (φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)) (h : (Fin (m + k) → ZMod 2) → ZMod 2)
    (V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)) :
    IsMSubspace (mmProdForm φ h) (V.map (evenBlockEquiv m k hk).symm.toLinearMap) ↔
      IsMSubspace (evenMMForm hk φ h) V := by
  have htr := isMSubspace_comp_linearEquiv_translate_iff (evenMMForm hk φ h)
    (evenBlockEquiv m k hk) 0 (V.map (evenBlockEquiv m k hk).symm.toLinearMap)
  rw [show (fun xy ↦ evenMMForm hk φ h (evenBlockEquiv m k hk xy + 0)) = mmProdForm φ h from
    funext fun ⟨_, _⟩ ↦ by simp, map_map_symm_linearEquiv] at htr
  exact htr

/-- For $k < m$ with $m + k \ge 2$ and $\varphi : \mathbb{F}_2^{m+k} \to \mathbb{F}_2^{m-k}$
satisfying $(P_1^*)$, every $\mathcal{M}$-subspace $V$ of `BooleanFunction.evenMMForm` has
dimension at most $m - k$. -/
theorem finrank_le_of_hasPropP1Star_of_isMSubspace_evenMMForm {m k : ℕ} (hk : k < m)
    (hmk : 2 ≤ m + k) {φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)}
    (hφ : HasPropP1Star φ) (h : (Fin (m + k) → ZMod 2) → ZMod 2)
    {V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hV : IsMSubspace (evenMMForm hk.le φ h) V) :
    Module.finrank (ZMod 2) V ≤ m - k := by
  let W := V.map (evenBlockEquiv m k hk.le).symm.toLinearMap
  have hW : IsMSubspace (mmProdForm φ h) W :=
    (isMSubspace_mmProdForm_map_symm_iff hk.le φ h V).mpr hV
  rw [← LinearEquiv.finrank_map_eq (evenBlockEquiv m k hk.le).symm V]
  change Module.finrank (ZMod 2) W ≤ m - k
  have hpr₂ := finrank_map_snd_le_one_of_hasPropP1Star hφ h hW
  have hrn := finrank_map_snd_add_finrank_comap_inl W
  set pr₂ := LinearMap.snd (ZMod 2) (Fin (m - k) → ZMod 2) (Fin (m + k) → ZMod 2)
  set U := W.comap (LinearMap.inl (ZMod 2) (Fin (m - k) → ZMod 2) (Fin (m + k) → ZMod 2))
  have hUle : Module.finrank (ZMod 2) U ≤ m - k := by
    simpa [Module.finrank_fin_fun] using U.finrank_le
  by_contra! hgt
  have hUtop : U = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [Module.finrank_fin_fun]; omega)
  have hpr₂_ne : W.map pr₂ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hrn; omega
  obtain ⟨_, ⟨⟨b₁, b₂⟩, hbW, rfl⟩, hb₂_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hpr₂_ne
  refine hasNoNonzeroLinearStructures_of_hasPropP1Star hmk hφ b₂ hb₂_ne
    ⟨0, fun y ↦ funext fun i ↦ ?_⟩
  have huW : (Pi.single i (1 : ZMod 2), (0 : Fin (m + k) → ZMod 2)) ∈ W := by
    change Pi.single i (1 : ZMod 2) ∈ U; rw [hUtop]; trivial
  simpa [secondDeriv_mmProdForm] using
    isMSubspace_iff_apply.mp hW (Pi.single i 1, 0) huW (b₁, b₂) hbW (0, y)

/-- Hyperplane-orthogonality criterion for uniqueness of the canonical $(m - k)$-dimensional
$\mathcal{M}$-subspace of `BooleanFunction.evenMMForm` under $(P_1^*)$ ($k < m$). -/
theorem unique_canonicalEvenMSubspace_evenMMForm_iff {m k : ℕ} (hk : k < m)
    {φ : (Fin (m + k) → ZMod 2) → (Fin (m - k) → ZMod 2)} (hφ : HasPropP1Star φ)
    (h : (Fin (m + k) → ZMod 2) → ZMod 2) :
    (∀ V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
        Module.finrank (ZMod 2) V = m - k → IsMSubspace (evenMMForm hk.le φ h) V →
          V = canonicalEvenMSubspace m k hk.le) ↔
      ¬ ∃ (b₂ : Fin (m + k) → ZMod 2) (U : Submodule (ZMod 2) (Fin (m - k) → ZMod 2)),
        b₂ ≠ 0 ∧ Module.finrank (ZMod 2) U = m - k - 1 ∧
          ∀ u ∈ U, ∀ y : Fin (m + k) → ZMod 2, dotProduct u (firstDeriv b₂ φ y) = 0 := by
  let e := evenBlockEquiv m k hk.le
  let E := canonicalProdMSubspace (m - k) (m + k)
  constructor
  · rintro huniq ⟨b₂, U, hb₂, hUdim, horth⟩
    let S : Submodule (ZMod 2) (Fin (m + k) → ZMod 2) := Submodule.span (ZMod 2) {b₂}
    let W := Submodule.prod U S
    have hWdim : Module.finrank (ZMod 2) W = m - k := by
      let eProd : W ≃ₗ[ZMod 2] (U × S) :=
        { toFun := fun w ↦ (⟨w.val.1, w.property.1⟩, ⟨w.val.2, w.property.2⟩)
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          invFun := fun us ↦ ⟨(us.1.val, us.2.val), ⟨us.1.property, us.2.property⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [eProd.finrank_eq, Module.finrank_prod, hUdim, finrank_span_singleton hb₂]; omega
    have hmem_S : ∀ z ∈ S, z = 0 ∨ z = b₂ := fun z hz ↦ by
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
    have hWM : IsMSubspace (mmProdForm φ h) W := by
      rw [isMSubspace_iff_apply]; rintro ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩ ⟨b₁, b₂'⟩ ⟨hb₁, hb₂'⟩ ⟨x, y⟩
      rw [secondDeriv_mmProdForm]
      rcases hmem_S a₂ ha₂ with ha0 | hab <;> rcases hmem_S b₂' hb₂' with hb0 | hbb
      · subst ha0; subst hb0; simp
      · subst ha0; rw [hbb]; simp [horth a₁ ha₁ y]
      · rw [hab]; subst hb0; simp [horth b₁ hb₁ y]
      · rw [hab, hbb]; simp [horth a₁ ha₁ (y + b₂), horth b₁ hb₁ (y + b₂)]
    have hVM : IsMSubspace (evenMMForm hk.le φ h) (W.map e.toLinearMap) := by
      rw [← isMSubspace_mmProdForm_map_symm_iff hk.le φ h, map_symm_map_linearEquiv]; exact hWM
    have hVE := huniq (W.map e.toLinearMap) (by rw [LinearEquiv.finrank_map_eq, hWdim]) hVM
    have hmemV : e (0, b₂) ∈ canonicalEvenMSubspace m k hk.le :=
      hVE ▸ ⟨(0, b₂), ⟨U.zero_mem, Submodule.subset_span rfl⟩, rfl⟩
    rw [evenBlockEquiv_mem_canonicalEvenMSubspace_iff] at hmemV; exact hb₂ hmemV
  · intro hno V hVdim hVM; by_contra hne
    let W := V.map e.symm.toLinearMap
    have hWdim : Module.finrank (ZMod 2) W = m - k := by rw [LinearEquiv.finrank_map_eq, hVdim]
    have hWM : IsMSubspace (mmProdForm φ h) W :=
      (isMSubspace_mmProdForm_map_symm_iff hk.le φ h V).mpr hVM
    have hWE : W ≠ E := fun hWE_eq ↦ hne <| by
      have hmap : W.map e.toLinearMap = canonicalEvenMSubspace m k hk.le := by rw [hWE_eq]; rfl
      dsimp only [W] at hmap; rwa [map_map_symm_linearEquiv e V] at hmap
    have hnot_le : ¬ (W ≤ E) := fun hle ↦
      hWE (Submodule.eq_of_le_of_finrank_eq hle (by rw [hWdim, finrank_canonicalProdMSubspace]))
    obtain ⟨⟨b₁, b₂⟩, hbW, hbE⟩ : ∃ z ∈ W, z ∉ E := by by_contra! hall; exact hnot_le hall
    have hb₂ : b₂ ≠ 0 := by simpa [E] using hbE
    have hpr₂_le := finrank_map_snd_le_one_of_hasPropP1Star hφ h hWM
    have hrn := finrank_map_snd_add_finrank_comap_inl W
    set pr₂ := LinearMap.snd (ZMod 2) (Fin (m - k) → ZMod 2) (Fin (m + k) → ZMod 2)
    set U := W.comap (LinearMap.inl (ZMod 2) (Fin (m - k) → ZMod 2) (Fin (m + k) → ZMod 2))
    have hpr₂_pos : 1 ≤ Module.finrank (ZMod 2) (W.map pr₂) := by
      refine Nat.pos_of_ne_zero fun h0 ↦ hb₂ ?_
      have hb_mem : b₂ ∈ W.map pr₂ := ⟨(b₁, b₂), hbW, rfl⟩
      rwa [Submodule.finrank_eq_zero.mp h0, Submodule.mem_bot] at hb_mem
    refine hno ⟨b₂, U, hb₂, by omega, fun u hu y ↦ ?_⟩
    simpa [secondDeriv_mmProdForm] using isMSubspace_iff_apply.mp hWM (u, 0) hu (b₁, b₂) hbW (0, y)

/-- For $m \ge 2$, every mapping $\pi : \mathbb{F}_2^m \to \mathbb{F}_2^m$ satisfying $(P_1)$ has
no nonzero linear structures. -/
theorem hasNoNonzeroLinearStructures_of_hasPropP1 {m : ℕ} (hm : 2 ≤ m)
    {π : (Fin m → ZMod 2) → (Fin m → ZMod 2)} (hπ : HasPropP1 π) :
    HasNoNonzeroLinearStructures π := hasNoNonzeroLinearStructures_of_hasPropP1Star hm hπ

/-- For $m \ge 2$ and any $(P_1)$ permutation $\pi : \mathbb{F}_2^m \to \mathbb{F}_2^m$, the
canonical subspace $\mathbb{F}_2^m \times \{0_m\}$ is the unique $m$-dimensional
$\mathcal{M}$-subspace of `BooleanFunction.equalMMForm`. -/
theorem eq_canonicalEqualMSubspace_of_hasPropP1_of_bijective {m : ℕ} (hm : 2 ≤ m)
    {π : (Fin m → ZMod 2) → (Fin m → ZMod 2)} (hπ : HasPropP1 π) (hbij : Function.Bijective π)
    (h : (Fin m → ZMod 2) → ZMod 2) {V : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2)}
    (hdim : Module.finrank (ZMod 2) V = m) (hV : IsMSubspace (equalMMForm π h) V) :
    V = canonicalEqualMSubspace m := by
  have hm0 : 0 < m := by omega
  have huniq : ∀ W : Submodule (ZMod 2) (Fin (2 * m) → ZMod 2),
      Module.finrank (ZMod 2) W = m - 0 → IsMSubspace (evenMMForm hm0.le π h) W →
        W = canonicalEvenMSubspace m 0 hm0.le := by
    rw [unique_canonicalEvenMSubspace_evenMMForm_iff hm0 hπ h]
    rintro ⟨b₂, U, hb₂, hUdim, horth⟩
    let Uperp : Submodule (ZMod 2) (Fin m → ZMod 2) :=
      { carrier := {z | ∀ u ∈ U, dotProduct u z = 0}, zero_mem' := fun _ _ ↦ by simp
        add_mem' := fun hz₁ hz₂ u hu ↦ by rw [dotProduct_add, hz₁ u hu, hz₂ u hu, add_zero]
        smul_mem' := fun _ _ hz u hu ↦ by rw [dotProduct_smul, hz u hu, smul_zero] }
    let res : (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) U :=
      { toFun := fun z ↦ (dotProductDualEquiv m z).comp U.subtype
        map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp }
    have hker : LinearMap.ker res = Uperp := by
      ext z; simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply, Subtype.forall]
      exact forall_congr' fun u ↦ forall_congr' fun _ ↦ by
        change dotProduct z u = 0 ↔ dotProduct u z = 0; rw [dotProduct_comm]
    obtain ⟨U', hU'⟩ := U.exists_isCompl
    let pU := Submodule.prodEquivOfIsCompl U U' hU'
    have hsurj : LinearMap.range res = ⊤ := LinearMap.range_eq_top.mpr fun φ ↦ by
      let Λ := (φ.coprod (0 : U' →ₗ[ZMod 2] ZMod 2)).comp pU.symm.toLinearMap
      refine ⟨(dotProductDualEquiv m).symm Λ, ?_⟩; ext u
      have hsymm : pU.symm u.val = (u, 0) := pU.symm_apply_eq.mpr (by simp [pU])
      change dotProductDualEquiv m ((dotProductDualEquiv m).symm Λ) u.val = φ u
      rw [LinearEquiv.apply_symm_apply]; simp [Λ, hsymm]
    have hdual_dim : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) U) = m - 1 := by
      rw [(Module.finBasis (ZMod 2) U).toDualEquiv.symm.finrank_eq, hUdim]; omega
    have hrn := LinearMap.finrank_range_add_finrank_ker res
    rw [hsurj, finrank_top, hdual_dim, hker, Module.finrank_fin_fun] at hrn
    have hperp_le : Module.finrank (ZMod 2) Uperp ≤ 1 := by omega
    have hne_zero : ∀ y : Fin m → ZMod 2, firstDeriv b₂ π y ≠ 0 := fun y h0 ↦ by
      rw [firstDeriv_apply] at h0; exact hb₂ (by simpa using hbij.1 (eq_of_add_eq_zero_zmod2 h0))
    refine hasNoNonzeroLinearStructures_of_hasPropP1 hm hπ b₂ hb₂ ⟨firstDeriv b₂ π 0, fun y ↦ ?_⟩
    rcases eq_zero_or_eq_of_finrank_le_one hperp_le
        ⟨firstDeriv b₂ π y, fun u hu ↦ horth u hu y⟩
        ⟨firstDeriv b₂ π 0, fun u hu ↦ horth u hu 0⟩ with h0 | h0 | heq
    · exact False.elim (hne_zero y (congrArg Subtype.val h0))
    · exact False.elim (hne_zero 0 (congrArg Subtype.val h0))
    · exact congrArg Subtype.val heq
  exact huniq V hdim hV

/-- For every bijection $\pi : \mathbb{F}_2^2 \to \mathbb{F}_2^2$, $D_{e_0} D_{e_1} \pi = 0$. -/
theorem secondDeriv_fin_two_of_bijective {π : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2)}
    (hπ : Function.Bijective π) : secondDeriv (Pi.single 0 1) (Pi.single 1 1) π = 0 := by
  have huniv : (Finset.univ : Finset (Fin 2 → ZMod 2)) =
      {Pi.single 1 1 + Pi.single 0 1, Pi.single 0 1, Pi.single 1 1, 0} := by decide
  have hsum_id : ∀ i : Fin 2, (∑ u : Fin 2 → ZMod 2, u i) = 0 := by decide
  ext y i; rw [secondDeriv_apply]; simp only [Pi.add_apply, Pi.zero_apply]
  have hsum4 : (∑ z : Fin 2 → ZMod 2, π (y + z) i) =
      π (y + Pi.single 1 1 + Pi.single 0 1) i + π (y + Pi.single 0 1) i +
        π (y + Pi.single 1 1) i + π y i := by
    conv_lhs => rw [huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc, add_zero]
    abel_nf
  rw [← hsum4]
  exact (((Equiv.addLeft y).trans (Equiv.ofBijective π hπ)).sum_comp (fun u ↦ u i)).trans
    (hsum_id i)

/-- On $\mathbb{F}_2^2$, no bijection $\pi : \mathbb{F}_2^2 \to \mathbb{F}_2^2$ satisfies property
$(P_1)$. -/
theorem not_hasPropP1_of_bijective_fin_two {π : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2)}
    (hπ : Function.Bijective π) : ¬ HasPropP1 π := fun hp1 ↦
  hasPropP1_iff_forall_ne.mp hp1 _ _ (by decide) (by decide) (by decide)
    (secondDeriv_fin_two_of_bijective hπ)

/-- Nyberg's finite-field inversion permutation $\pi = \Phi \circ (\cdot)^{-1} \circ \Phi^{-1}$ on
$\mathbb{F}_2^m$ induced by $\Phi : \mathbb{F}_{2^m} \simeq_{\mathbb{F}_2} \mathbb{F}_2^m$. -/
noncomputable def nybergPerm {m : ℕ} (Φ : GaloisField 2 m ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    (Fin m → ZMod 2) → (Fin m → ZMod 2) := fun y ↦ Φ ((Φ.symm y)⁻¹)

lemma nybergPerm_def {m : ℕ} (Φ : GaloisField 2 m ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    nybergPerm Φ = fun y ↦ Φ ((Φ.symm y)⁻¹) := rfl

@[simp, grind =] lemma nybergPerm_apply {m : ℕ} (Φ : GaloisField 2 m ≃ₗ[ZMod 2] (Fin m → ZMod 2))
    (y : Fin m → ZMod 2) : nybergPerm Φ y = Φ ((Φ.symm y)⁻¹) := rfl

/-- `BooleanFunction.nybergPerm` is an involution ($\pi \circ \pi = \mathrm{id}$). -/
theorem involutive_nybergPerm {m : ℕ} (Φ : GaloisField 2 m ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    Function.Involutive (nybergPerm Φ) := fun y ↦ by simp [nybergPerm_apply]

/-- `BooleanFunction.nybergPerm` is bijective. -/
theorem bijective_nybergPerm {m : ℕ} (Φ : GaloisField 2 m ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    Function.Bijective (nybergPerm Φ) := (involutive_nybergPerm Φ).bijective

private lemma secondDeriv_inv_char_two {K : Type*} [Field K] [Module (ZMod 2) K]
    {a b x : K} (hx : x ≠ 0) (hxa : x + a ≠ 0) (hxb : x + b ≠ 0) (hxab : x + a + b ≠ 0) :
    secondDeriv a b (Inv.inv : K → K) x =
      a * b * (a + b) / (x * (x + a) * (x + b) * (x + a + b)) := by
  have h2 : (2 : K) = 0 := by rw [← one_add_one_eq_two]; exact add_self_zmod2 (1 : K)
  let D : K := x * (x + a) * (x + b) * (x + a + b)
  rw [secondDeriv_apply, add_right_comm x b a,
    eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hx hxa) hxb) hxab : D ≠ 0)]
  have t1 : (x + a + b)⁻¹ * D = x * (x + a) * (x + b) := by
    dsimp [D]; rw [mul_comm _ (x + a + b), inv_mul_cancel_left₀ hxab]
  have t2 : (x + a)⁻¹ * D = x * (x + b) * (x + a + b) := by
    rw [show D = (x + a) * (x * (x + b) * (x + a + b)) by dsimp [D]; ring, inv_mul_cancel_left₀ hxa]
  have t3 : (x + b)⁻¹ * D = x * (x + a) * (x + a + b) := by
    rw [show D = (x + b) * (x * (x + a) * (x + a + b)) by dsimp [D]; ring, inv_mul_cancel_left₀ hxb]
  have t4 : x⁻¹ * D = (x + a) * (x + b) * (x + a + b) := by
    rw [show D = x * ((x + a) * (x + b) * (x + a + b)) by dsimp [D]; ring, inv_mul_cancel_left₀ hx]
  calc ((x + a + b)⁻¹ + (x + a)⁻¹ + (x + b)⁻¹ + x⁻¹) * D
      = (x + a + b)⁻¹ * D + (x + a)⁻¹ * D + (x + b)⁻¹ * D + x⁻¹ * D := by ring
    _ = x * (x + a) * (x + b) + x * (x + b) * (x + a + b) +
          x * (x + a) * (x + a + b) + (x + a) * (x + b) * (x + a + b) := by rw [t1, t2, t3, t4]
    _ = a * b * (a + b) +
          2 * (2 * x ^ 3 + 3 * (a + b) * x ^ 2 + (a ^ 2 + 3 * a * b + b ^ 2) * x) := by ring
    _ = a * b * (a + b) := by rw [h2, zero_mul, add_zero]

/-- For $m \ge 3$, finite-field inversion $x \mapsto x^{-1}$ on $\mathbb{F}_{2^m}$ satisfies
property $(P_1^*)$. -/
theorem hasPropP1Star_inv_galoisField {m : ℕ} (hm : 3 ≤ m) :
    HasPropP1Star (Inv.inv : GaloisField 2 m → GaloisField 2 m) := by
  classical
  rw [hasPropP1Star_iff_forall_ne]; intro a b ha hb hab hzero
  let Φ : GaloisField 2 m ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    LinearEquiv.ofFinrankEq (GaloisField 2 m) (Fin m → ZMod 2)
      (by rw [GaloisField.finrank 2 (by omega), Module.finrank_fin_fun])
  let S : Finset (Fin m → ZMod 2) := {Φ 0, Φ a, Φ b, Φ (a + b)}
  have hScard : S.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  have huniv : S.card < (Finset.univ : Finset (Fin m → ZMod 2)).card :=
    calc S.card ≤ 4 := hScard
      _ < 8 := by decide
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
      _ = (Finset.univ : Finset (Fin m → ZMod 2)).card := by simp
  obtain ⟨u, _, huS⟩ := Finset.exists_mem_notMem_of_card_lt_card huniv
  let x : GaloisField 2 m := Φ.symm u; have hΦx : Φ x = u := Φ.apply_symm_apply u
  have hx : x ≠ 0 := fun h ↦ huS (by simp [S, ← hΦx, h])
  have hxa : x + a ≠ 0 := fun h ↦ huS (by simp [S, ← hΦx, eq_of_add_eq_zero_zmod2 h])
  have hxb : x + b ≠ 0 := fun h ↦ huS (by simp [S, ← hΦx, eq_of_add_eq_zero_zmod2 h])
  have hxab : x + a + b ≠ 0 := fun h ↦ by
    rw [add_assoc] at h; exact huS (by simp [S, ← hΦx, eq_of_add_eq_zero_zmod2 h])
  have hval := congr_fun hzero x
  rw [secondDeriv_inv_char_two hx hxa hxb hxab, Pi.zero_apply] at hval
  exact div_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (fun h ↦ hab (eq_of_add_eq_zero_zmod2 h)))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hx hxa) hxb) hxab) hval

/-- Nyberg's theorem: for $m \ge 3$, `BooleanFunction.nybergPerm` satisfies property $(P_1)$. -/
theorem hasPropP1_nybergPerm {m : ℕ} (hm : 3 ≤ m)
    (Φ : GaloisField 2 m ≃ₗ[ZMod 2] (Fin m → ZMod 2)) : HasPropP1 (nybergPerm Φ) :=
  ((hasPropP1Star_inv_galoisField hm).comp_linearEquiv Φ.symm).linearEquiv_comp Φ

/-- Existence of self-inverse $(P_1)$ permutations on $\mathbb{F}_2^m$ for every $m \ge 3$. -/
theorem exists_bijective_hasPropP1 {m : ℕ} (hm : 3 ≤ m) :
    ∃ π : (Fin m → ZMod 2) → (Fin m → ZMod 2),
      Function.Bijective π ∧ Function.Involutive π ∧ HasPropP1 π := by
  let Φ : GaloisField 2 m ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
    LinearEquiv.ofFinrankEq (GaloisField 2 m) (Fin m → ZMod 2)
      (by rw [GaloisField.finrank 2 (by omega), Module.finrank_fin_fun])
  exact ⟨nybergPerm Φ, bijective_nybergPerm Φ, involutive_nybergPerm Φ, hasPropP1_nybergPerm hm Φ⟩

/-! ### Sharpness Counterexamples at $m = 1$ and $m = 3$ -/

/-- Sharpness of $m \ge 2$: at $m = 1$, $\mathrm{id}$ on $\mathbb{F}_2^1$ is bijective and
satisfies $(P_1)$ vacuously, yet possesses a nonzero linear structure and `equalMMForm id 0` admits
a $1$-dimensional $\mathcal{M}$-subspace distinct from `canonicalEqualMSubspace 1`. -/
theorem hasPropP1_id_fin_one_and_exists_ne_canonicalEqualMSubspace :
    Function.Bijective (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) ∧
      HasPropP1 (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) ∧
      ¬ HasNoNonzeroLinearStructures (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) ∧
      ∃ V : Submodule (ZMod 2) (Fin (2 * 1) → ZMod 2),
        Module.finrank (ZMod 2) V = 1 ∧
          IsMSubspace (equalMMForm (id : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) 0) V ∧
          V ≠ canonicalEqualMSubspace 1 := by
  refine ⟨Function.bijective_id, ?_, ?_, ?_⟩
  · rw [hasPropP1_iff_forall_ne]; intro v w hv hw hvw; exfalso; apply hvw; ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rcases zmod2_eq_zero_or_one (v 0) with hv0 | hv0
    · exact False.elim (hv (funext fun j ↦ Subsingleton.elim j 0 ▸ hv0))
    · rcases zmod2_eq_zero_or_one (w 0) with hw0 | hw0
      · exact False.elim (hw (funext fun j ↦ Subsingleton.elim j 0 ▸ hw0))
      · rw [hv0, hw0]
  · rw [hasNoNonzeroLinearStructures_iff]; push Not
    let v : Fin 1 → ZMod 2 := fun _ ↦ 1
    refine ⟨v, fun h ↦ by simpa [v] using congr_fun h 0, v, fun x ↦ funext fun i ↦ ?_⟩
    rw [firstDeriv_apply]; change (x i + 1) + x i = 1
    calc (x i + 1) + x i = (x i + x i) + 1 := by ring
      _ = 1 := by rw [add_self_zmod2, zero_add]
  · let z₀ : Fin (2 * 1) → ZMod 2 := equalBlockEquiv 1 (0, fun _ ↦ 1)
    have hz₀ : z₀ ≠ 0 := fun h0 ↦ by
      have hpair : ((0 : Fin 1 → ZMod 2), (fun _ : Fin 1 ↦ (1 : ZMod 2))) = (0, 0) :=
        (equalBlockEquiv 1).injective (by simpa [z₀] using h0)
      simpa using congr_fun (congrArg Prod.snd hpair) 0
    let V := Submodule.span (ZMod 2) {z₀}
    have hVdim : Module.finrank (ZMod 2) V = 1 := finrank_span_singleton hz₀
    refine ⟨V, hVdim, isMSubspace_of_finrank_le_one _ V hVdim.le, fun hVE ↦ ?_⟩
    have hmem : z₀ ∈ canonicalEqualMSubspace 1 := hVE ▸ Submodule.subset_span rfl
    rw [equalBlockEquiv_mem_canonicalEqualMSubspace_iff] at hmem
    simpa using congr_fun hmem 0

/-- Non-bijective cubic mapping $\pi(y_0, y_1, y_2) = (y_0 y_1, 0, y_0 y_1 y_2)$ on $\mathbb{F}_2^3$
witnessing sharpness of bijectivity in canonical $\mathcal{M}$-subspace uniqueness. -/
def cubicP1Map (y : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 := ![y 0 * y 1, 0, y 0 * y 1 * y 2]

lemma cubicP1Map_def (y : Fin 3 → ZMod 2) : cubicP1Map y = ![y 0 * y 1, 0, y 0 * y 1 * y 2] := rfl

@[simp, grind =] lemma cubicP1Map_zero (y : Fin 3 → ZMod 2) : cubicP1Map y 0 = y 0 * y 1 := rfl

@[simp, grind =] lemma cubicP1Map_one (y : Fin 3 → ZMod 2) : cubicP1Map y 1 = 0 := rfl

@[simp, grind =] lemma cubicP1Map_two (y : Fin 3 → ZMod 2) :
    cubicP1Map y 2 = y 0 * y 1 * y 2 := rfl

private lemma quad_minor_zmod2 : ∀ a₀ b₀ a₁ b₁ : ZMod 2,
    (b₀ + a₀) * (b₁ + a₁) + a₀ * a₁ + b₀ * b₁ = a₀ * b₁ + a₁ * b₀ := by decide

private lemma one_add_mul_cancel_zmod2 : ∀ c x : ZMod 2, (1 + c) * x + c * x = x := by decide

private lemma cubic_minor_extract (a₀ b₀ a₁ b₁ a₂ b₂ : ZMod 2) :
    ((1 + b₀ + a₀) * (b₁ + a₁) * (b₂ + a₂) + (1 + a₀) * a₁ * a₂ + (1 + b₀) * b₁ * b₂) +
      ((b₀ + a₀) * (b₁ + a₁) * (b₂ + a₂) + a₀ * a₁ * a₂ + b₀ * b₁ * b₂) =
        a₁ * b₂ + a₂ * b₁ := by
  rw [← quad_minor_zmod2 a₁ b₁ a₂ b₂]
  calc ((1 + b₀ + a₀) * (b₁ + a₁) * (b₂ + a₂) + (1 + a₀) * a₁ * a₂ + (1 + b₀) * b₁ * b₂) +
        ((b₀ + a₀) * (b₁ + a₁) * (b₂ + a₂) + a₀ * a₁ * a₂ + b₀ * b₁ * b₂)
      = ((1 + (b₀ + a₀)) * ((b₁ + a₁) * (b₂ + a₂)) + (b₀ + a₀) * ((b₁ + a₁) * (b₂ + a₂))) +
        ((1 + a₀) * (a₁ * a₂) + a₀ * (a₁ * a₂)) +
        ((1 + b₀) * (b₁ * b₂) + b₀ * (b₁ * b₂)) := by ring
    _ = (b₁ + a₁) * (b₂ + a₂) + a₁ * a₂ + b₁ * b₂ := by simp only [one_add_mul_cancel_zmod2]

/-- `BooleanFunction.cubicP1Map` satisfies property $(P_1)$ on $\mathbb{F}_2^3$. -/
theorem hasPropP1_cubicP1Map : HasPropP1 cubicP1Map := by
  rw [hasPropP1_iff_forall_ne]; intro v w hv hw hvw hzero
  have hm01 : v 0 * w 1 + v 1 * w 0 = 0 := by
    simpa [secondDeriv_apply, quad_minor_zmod2] using congr_fun (congr_fun hzero 0) 0
  have hm12 : v 1 * w 2 + v 2 * w 1 = 0 := by
    have ha := congr_fun (congr_fun hzero (Pi.single 0 1)) 2
    have hb := congr_fun (congr_fun hzero 0) 2
    simp only [secondDeriv_apply, Pi.add_apply, Pi.zero_apply, zero_add, cubicP1Map_two,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0), mul_zero, add_zero] at ha hb
    rw [← cubic_minor_extract (v 0) (w 0) (v 1) (w 1) (v 2) (w 2), ha, hb, add_zero]
  have hm02 : v 0 * w 2 + v 2 * w 0 = 0 := by
    have ha := congr_fun (congr_fun hzero (Pi.single 1 1)) 2
    have hb := congr_fun (congr_fun hzero 0) 2
    simp only [secondDeriv_apply, Pi.add_apply, Pi.zero_apply, zero_add, cubicP1Map_two,
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1), mul_zero, zero_mul, add_zero] at ha hb
    have hrew := cubic_minor_extract (v 1) (w 1) (v 0) (w 0) (v 2) (w 2)
    rw [← hrew]
    convert congrArg₂ (· + ·) ha hb using 1 <;> ring
  have hminor : ∀ i j : Fin 3, v i * w j + v j * w i = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    all_goals first | exact add_self_zmod2 _ | exact hm01 | exact hm12 | exact hm02 |
      (rw [add_comm]; first | exact hm01 | exact hm12 | exact hm02)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, v i₀ = 1 := by
    by_contra! hall; exact hv (funext fun i ↦ (zmod2_eq_zero_or_one (v i)).resolve_right (hall i))
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 3, w j₀ = 1 := by
    by_contra! hall; exact hw (funext fun j ↦ (zmod2_eq_zero_or_one (w j)).resolve_right (hall j))
  have hwi₀ : w i₀ = 1 := by
    have hm := hminor i₀ j₀; rw [hi₀, hj₀, one_mul] at hm
    rcases zmod2_eq_zero_or_one (w i₀) with hw0 | hw1
    · rw [hw0, mul_zero, add_zero] at hm; exact absurd hm one_ne_zero
    · exact hw1
  refine hvw (funext fun k ↦ eq_of_add_eq_zero_zmod2 ?_)
  have hm := hminor i₀ k; rwa [hi₀, hwi₀, one_mul, mul_one, add_comm] at hm

/-- `BooleanFunction.cubicP1Map` is not bijective. -/
theorem not_bijective_cubicP1Map : ¬ Function.Bijective cubicP1Map := fun hbij ↦ by
  obtain ⟨y, hy⟩ := hbij.2 (Pi.single 1 1); simpa using congr_fun hy 1

/-- Sharpness of bijectivity: `equalMMForm cubicP1Map 0` on $\mathbb{F}_2^6$ admits a
$3$-dimensional $\mathcal{M}$-subspace distinct from `canonicalEqualMSubspace 3`, even though
`BooleanFunction.cubicP1Map` satisfies $(P_1)$. -/
theorem exists_isMSubspace_cubicP1Map_ne_canonicalEqualMSubspace :
    ∃ V : Submodule (ZMod 2) (Fin (2 * 3) → ZMod 2),
      Module.finrank (ZMod 2) V = 3 ∧
        IsMSubspace (equalMMForm cubicP1Map 0) V ∧
        V ≠ canonicalEqualMSubspace 3 := by
  by_contra! hall
  have hiff := (unique_canonicalEvenMSubspace_evenMMForm_iff (by decide : 0 < 3)
    hasPropP1_cubicP1Map 0).mp hall
  let b₂ : Fin 3 → ZMod 2 := Pi.single 2 1
  let pr2 : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 2
  have hsurj : LinearMap.range pr2 = ⊤ :=
    LinearMap.range_eq_top.mpr fun c ↦ ⟨Pi.single 2 c, by simp [pr2]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker pr2
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
  have hUdim : Module.finrank (ZMod 2) (LinearMap.ker pr2) = 2 := by omega
  refine hiff ⟨b₂, LinearMap.ker pr2, by decide, hUdim, fun u hu y ↦ ?_⟩
  let u' : Fin 3 → ZMod 2 := u; let y' : Fin 3 → ZMod 2 := y
  have hu2 : u' 2 = 0 := hu
  change dotProduct u' (firstDeriv b₂ cubicP1Map y') = 0
  rw [dotProduct, Fin.sum_univ_three]
  simp [firstDeriv_apply, b₂, hu2, add_self_zmod2]

end PropP1AndNyberg

end BooleanFunction
