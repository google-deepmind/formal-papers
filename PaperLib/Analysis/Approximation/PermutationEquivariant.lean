module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Permutation Equivariance, Alternating Coupling Blocks, and Self-Attention

This module develops reusable symmetry, invertibility, and smoothness infrastructure for
permutation-equivariant sequence architectures on token spaces `ι → α` and real token matrices
`ι → d → ℝ`:

1. **Permutation equivariance and invariance**: `Function.IsPermEquivariant`,
   `Function.IsPermInvariant`, and `Function.IsPairPermEquivariant`, algebraic and compositional
   closure, equivalence with permutation-matrix multiplication (`Equiv.Perm.permMatrix`), smooth
   tokenwise maps `Function.tokenwiseMap`, and identical-token indistinguishability.
2. **Alternating additive coupling blocks**: `Function.upperCoupling`, `Function.lowerCoupling`,
   explicit bundled equivalences `Function.upperCouplingEquiv` and `Function.lowerCouplingEquiv`,
   finite alternating chains `Function.leapfrogChain` and `Function.leapfrogChainEquiv`, and
   preservation of `ContDiff` regularity and pair permutation equivariance.
3. **Scaled dot-product self-attention and multi-head attention**: `Function.attentionScore`,
   `Function.attentionWeight` (built on `Finset.softmax`), `Function.selfAttention`, and
   `Function.multiHeadAttention` on `ι → d → ℝ`, with simplex weight properties, permutation
   equivariance, and global `ContDiff ℝ ⊤` smoothness.
4. **Non-vacuity and sharpness witnesses on `Fin 2`**: positive witnesses via `selfAttention`,
   negative witnesses via `Function.positionalScaleFinTwo`, and positive/negative witnesses for
   `IsPermInvariant` and `IsPairPermEquivariant`.

## Main declarations

- `Function.IsPermEquivariant`, `Function.IsPermInvariant`, `Function.IsPairPermEquivariant`,
  `Function.isPermEquivariant_iff`, `Function.isPermInvariant_iff`,
  `Function.isPairPermEquivariant_iff`.
- `Function.isPermEquivariant_id`, `Function.IsPermEquivariant.comp`,
  `Function.IsPermEquivariant.add`, `Function.IsPermEquivariant.sub`,
  `Function.IsPermEquivariant.smul`, `Function.IsPermEquivariant.sum`,
  `Function.IsPermEquivariant.residual`, `Function.isPairPermEquivariant_id`,
  `Function.IsPairPermEquivariant.comp`, `Function.IsPairPermEquivariant.add`,
  `Function.IsPairPermEquivariant.residual`, `Function.IsPermEquivariant.prodMap`,
  `Function.IsPermInvariant.comp_isPermEquivariant`.
- `Function.isPermEquivariant_iff_permMatrix_mulVec`,
  `Function.isPermEquivariant_iff_permMatrix_mul`, `Function.tokenwiseMap`,
  `Function.isPermEquivariant_tokenwiseMap`, `Function.isPairPermEquivariant_tokenwiseProd`,
  `Function.contDiff_tokenwiseMap`, `Function.IsPermEquivariant.apply_eq_of_eq`,
  `Function.IsPairPermEquivariant.apply_eq_of_eq`, `Function.IsPermEquivariant.const_of_const`.
- `Function.upperCoupling`, `Function.lowerCoupling`, `Function.upperCouplingEquiv`,
  `Function.lowerCouplingEquiv`, `Function.upperCoupling_bijective`,
  `Function.lowerCoupling_bijective`, `Function.leapfrogChain`, `Function.leapfrogChainEquiv`,
  `Function.ContDiff.upperCoupling`, `Function.ContDiff.lowerCoupling`,
  `Function.ContDiff.upperCouplingEquiv_symm`, `Function.ContDiff.lowerCouplingEquiv_symm`,
  `Function.contDiff_leapfrogChain`, `Function.contDiff_leapfrogChainEquiv_symm`,
  `Function.IsPermEquivariant.upperCoupling`, `Function.IsPermEquivariant.lowerCoupling`,
  `Function.isPairPermEquivariant_leapfrogChain`.
- `Function.attentionScore`, `Function.attentionWeight`, `Function.selfAttention`,
  `Function.multiHeadAttention`, `Function.attentionScore_comp_perm`,
  `Function.attentionWeight_comp_perm`, `Function.attentionWeight_nonneg`,
  `Function.attentionWeight_pos`, `Function.sum_attentionWeight_eq_one`,
  `Function.isPermEquivariant_selfAttention`, `Function.contDiff_selfAttention`,
  `Function.isPermEquivariant_multiHeadAttention`, `Function.contDiff_multiHeadAttention`.
- `Function.selfAttention_fin2_isPermEquivariant_and_indistinguishable`,
  `Function.positionalScaleFinTwo`, `Function.not_isPermEquivariant_positionalScaleFinTwo`,
  `Function.positionalScaleFinTwo_separates_const_one`, `Function.exists_isPermInvariant_fin2`,
  `Function.exists_not_isPermInvariant_fin2`, `Function.exists_isPairPermEquivariant_fin2`,
  `Function.exists_not_isPairPermEquivariant_fin2`.

## References

* Qian Zhang, Shanqing Liu, Jerome Darbon, George Karniadakis, *A Transformer-based Approach for
  Real-time Multi-agent Path Planning with Varying Initial/Final Conditions*, arXiv:2610.30388
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Function

open scoped Matrix

/-! ### 1. Permutation equivariance and invariance on token sequences -/

section PermEquivariance

variable {ι α β γ δ ε ζ : Type*}

/-- A map `f : (ι → α) → (ι → β)` on token sequences is *permutation-equivariant* if permuting
input token indices by any `σ : Equiv.Perm ι` permutes output token indices by `σ`. -/
def IsPermEquivariant (f : (ι → α) → (ι → β)) : Prop :=
  ∀ (σ : Equiv.Perm ι) (x : ι → α), f (x ∘ σ) = f x ∘ σ

/-- A map `f : (ι → α) → β` on token sequences is *permutation-invariant* if permuting input token
indices by any `σ : Equiv.Perm ι` leaves its value unchanged. -/
def IsPermInvariant (f : (ι → α) → β) : Prop :=
  ∀ (σ : Equiv.Perm ι) (x : ι → α), f (x ∘ σ) = f x

/-- A map `f : (ι → α) × (ι → β) → (ι → γ) × (ι → δ)` on coupled token-sequence pairs is
*pair permutation-equivariant* if simultaneously permuting both input sequences by any
`σ : Equiv.Perm ι` permutes both output sequences by `σ`. -/
def IsPairPermEquivariant (f : (ι → α) × (ι → β) → (ι → γ) × (ι → δ)) : Prop :=
  ∀ (σ : Equiv.Perm ι) (x : ι → α) (y : ι → β),
    f (x ∘ σ, y ∘ σ) = ((f (x, y)).1 ∘ σ, (f (x, y)).2 ∘ σ)

lemma isPermEquivariant_def (f : (ι → α) → (ι → β)) :
    IsPermEquivariant f = ∀ (σ : Equiv.Perm ι) (x : ι → α), f (x ∘ σ) = f x ∘ σ := rfl

@[simp, grind =]
lemma isPermEquivariant_iff {f : (ι → α) → (ι → β)} :
    IsPermEquivariant f ↔ ∀ (σ : Equiv.Perm ι) (x : ι → α), f (x ∘ σ) = f x ∘ σ := Iff.rfl

lemma isPermInvariant_def (f : (ι → α) → β) :
    IsPermInvariant f = ∀ (σ : Equiv.Perm ι) (x : ι → α), f (x ∘ σ) = f x := rfl

@[simp, grind =]
lemma isPermInvariant_iff {f : (ι → α) → β} :
    IsPermInvariant f ↔ ∀ (σ : Equiv.Perm ι) (x : ι → α), f (x ∘ σ) = f x := Iff.rfl

lemma isPairPermEquivariant_def (f : (ι → α) × (ι → β) → (ι → γ) × (ι → δ)) :
    IsPairPermEquivariant f =
      ∀ (σ : Equiv.Perm ι) (x : ι → α) (y : ι → β),
        f (x ∘ σ, y ∘ σ) = ((f (x, y)).1 ∘ σ, (f (x, y)).2 ∘ σ) := rfl

@[simp, grind =]
lemma isPairPermEquivariant_iff {f : (ι → α) × (ι → β) → (ι → γ) × (ι → δ)} :
    IsPairPermEquivariant f ↔
      ∀ (σ : Equiv.Perm ι) (x : ι → α) (y : ι → β),
        f (x ∘ σ, y ∘ σ) = ((f (x, y)).1 ∘ σ, (f (x, y)).2 ∘ σ) := Iff.rfl

lemma isPermEquivariant_congr {f g : (ι → α) → (ι → β)} (h : ∀ x, f x = g x) :
    IsPermEquivariant f ↔ IsPermEquivariant g := by
  simp only [isPermEquivariant_iff, h]

lemma isPermInvariant_congr {f g : (ι → α) → β} (h : ∀ x, f x = g x) :
    IsPermInvariant f ↔ IsPermInvariant g := by
  simp only [isPermInvariant_iff, h]

lemma isPairPermEquivariant_congr {f g : (ι → α) × (ι → β) → (ι → γ) × (ι → δ)}
    (h : ∀ p, f p = g p) : IsPairPermEquivariant f ↔ IsPairPermEquivariant g := by
  simp only [isPairPermEquivariant_iff, h]

/-- The identity map on token sequences `ι → α` is permutation-equivariant. -/
theorem isPermEquivariant_id : IsPermEquivariant (id : (ι → α) → (ι → α)) := fun _ _ ↦ rfl

/-- Any constant map returning a constant token sequence `fun _ ↦ c` is permutation-equivariant. -/
theorem isPermEquivariant_const (c : β) :
    IsPermEquivariant (fun (_ : ι → α) (_ : ι) ↦ c) := fun _ _ ↦ rfl

/-- Any constant map on token sequences is permutation-invariant. -/
theorem isPermInvariant_const (c : β) : IsPermInvariant (fun (_ : ι → α) ↦ c) := fun _ _ ↦ rfl

/-- Composition of permutation-equivariant maps is permutation-equivariant. -/
theorem IsPermEquivariant.comp {f : (ι → α) → (ι → β)} {g : (ι → β) → (ι → γ)}
    (hg : IsPermEquivariant g) (hf : IsPermEquivariant f) :
    IsPermEquivariant (g ∘ f) := fun σ x ↦ by
  change g (f (x ∘ σ)) = g (f x) ∘ σ
  rw [hf σ x, hg σ (f x)]

/-- Pointwise sum of permutation-equivariant maps is permutation-equivariant. -/
theorem IsPermEquivariant.add [Add β] {f g : (ι → α) → (ι → β)}
    (hf : IsPermEquivariant f) (hg : IsPermEquivariant g) :
    IsPermEquivariant (fun x ↦ f x + g x) := fun σ x ↦
  funext fun i ↦ congr_arg₂ (· + ·) (congr_fun (hf σ x) i) (congr_fun (hg σ x) i)

/-- Pointwise difference of permutation-equivariant maps is permutation-equivariant. -/
theorem IsPermEquivariant.sub [Sub β] {f g : (ι → α) → (ι → β)}
    (hf : IsPermEquivariant f) (hg : IsPermEquivariant g) :
    IsPermEquivariant (fun x ↦ f x - g x) := fun σ x ↦
  funext fun i ↦ congr_arg₂ (· - ·) (congr_fun (hf σ x) i) (congr_fun (hg σ x) i)

/-- Pointwise negation of a permutation-equivariant map is permutation-equivariant. -/
theorem IsPermEquivariant.neg [Neg β] {f : (ι → α) → (ι → β)} (hf : IsPermEquivariant f) :
    IsPermEquivariant (fun x ↦ -f x) := fun σ x ↦
  funext fun i ↦ congr_arg (-·) (congr_fun (hf σ x) i)

/-- Scalar multiplication preserves permutation equivariance. -/
theorem IsPermEquivariant.smul {R : Type*} [SMul R β] {f : (ι → α) → (ι → β)} (c : R)
    (hf : IsPermEquivariant f) :
    IsPermEquivariant (fun x ↦ c • f x) := fun σ x ↦
  funext fun i ↦ congr_arg (c • ·) (congr_fun (hf σ x) i)

/-- Finite sums of permutation-equivariant maps are permutation-equivariant. -/
theorem IsPermEquivariant.sum {κ : Type*} [AddCommMonoid β] (s : Finset κ)
    {f : κ → (ι → α) → (ι → β)} (hf : ∀ k ∈ s, IsPermEquivariant (f k)) :
    IsPermEquivariant (fun x ↦ ∑ k ∈ s, f k x) := fun σ x ↦ by
  ext i
  simp only [Finset.sum_apply, comp_apply]
  exact Finset.sum_congr rfl fun k hk ↦ congr_fun (hf k hk σ x) i

/-- Adding a residual connection `fun x ↦ x + f x` preserves permutation equivariance. -/
theorem IsPermEquivariant.residual [Add α] {f : (ι → α) → (ι → α)}
    (hf : IsPermEquivariant f) : IsPermEquivariant (fun x ↦ x + f x) :=
  isPermEquivariant_id.add hf

/-- The identity map on pairs of token sequences is pair permutation-equivariant. -/
theorem isPairPermEquivariant_id :
    IsPairPermEquivariant (id : (ι → α) × (ι → β) → (ι → α) × (ι → β)) := fun _ _ _ ↦ rfl

/-- Composition of pair permutation-equivariant maps is pair permutation-equivariant. -/
theorem IsPairPermEquivariant.comp
    {f : (ι → α) × (ι → β) → (ι → γ) × (ι → δ)}
    {g : (ι → γ) × (ι → δ) → (ι → ε) × (ι → ζ)}
    (hg : IsPairPermEquivariant g) (hf : IsPairPermEquivariant f) :
    IsPairPermEquivariant (g ∘ f) := fun σ x y ↦ by
  change g (f (x ∘ σ, y ∘ σ)) = ((g (f (x, y))).1 ∘ σ, (g (f (x, y))).2 ∘ σ)
  rw [hf σ x y, hg σ (f (x, y)).1 (f (x, y)).2]

/-- Pointwise sum of pair permutation-equivariant maps is pair permutation-equivariant. -/
theorem IsPairPermEquivariant.add [Add γ] [Add δ]
    {f g : (ι → α) × (ι → β) → (ι → γ) × (ι → δ)}
    (hf : IsPairPermEquivariant f) (hg : IsPairPermEquivariant g) :
    IsPairPermEquivariant (fun p ↦ ((f p).1 + (g p).1, (f p).2 + (g p).2)) := fun σ x y ↦ by
  ext i
  · exact congr_arg₂ (· + ·) (congr_fun (congr_arg Prod.fst (hf σ x y)) i)
      (congr_fun (congr_arg Prod.fst (hg σ x y)) i)
  · exact congr_arg₂ (· + ·) (congr_fun (congr_arg Prod.snd (hf σ x y)) i)
      (congr_fun (congr_arg Prod.snd (hg σ x y)) i)

/-- Adding a residual connection on both components preserves pair permutation equivariance. -/
theorem IsPairPermEquivariant.residual [Add α] [Add β]
    {f : (ι → α) × (ι → β) → (ι → α) × (ι → β)} (hf : IsPairPermEquivariant f) :
    IsPairPermEquivariant (fun p ↦ (p.1 + (f p).1, p.2 + (f p).2)) :=
  isPairPermEquivariant_id.add hf

/-- Applying two permutation-equivariant maps independently to the two components of a pair
yields a pair permutation-equivariant map. -/
theorem IsPermEquivariant.prodMap {f : (ι → α) → (ι → γ)} {g : (ι → β) → (ι → δ)}
    (hf : IsPermEquivariant f) (hg : IsPermEquivariant g) :
    IsPairPermEquivariant (fun p : (ι → α) × (ι → β) ↦ (f p.1, g p.2)) := fun σ x y ↦ by
  simp only [hf σ x, hg σ y]

/-- Precomposing a permutation-invariant map with a permutation-equivariant map yields a
permutation-invariant map. -/
theorem IsPermInvariant.comp_isPermEquivariant {f : (ι → α) → (ι → β)} {g : (ι → β) → γ}
    (hg : IsPermInvariant g) (hf : IsPermEquivariant f) :
    IsPermInvariant (g ∘ f) := fun σ x ↦ by
  change g (f (x ∘ σ)) = g (f x)
  rw [hf σ x, hg σ (f x)]

/-! #### Bridge to permutation matrices -/

/-- For a map `f : (ι → R) → (ι → R)` over a commutative ring `R`, `Function.IsPermEquivariant f`
is equivalent to commutation with left multiplication by permutation matrices `σ.permMatrix R`. -/
theorem isPermEquivariant_iff_permMatrix_mulVec {R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {f : (ι → R) → (ι → R)} :
    IsPermEquivariant f ↔
      ∀ (σ : Equiv.Perm ι) (v : ι → R), f (σ.permMatrix R *ᵥ v) = σ.permMatrix R *ᵥ f v := by
  simp only [isPermEquivariant_iff, Matrix.permMatrix_mulVec]

private lemma permMatrix_mul_eq_comp {d R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (σ : Equiv.Perm ι) (X : Matrix ι d R) : σ.permMatrix R * X = X ∘ σ := by
  ext i j
  rw [Matrix.mul_apply]
  exact congr_fun (Matrix.permMatrix_mulVec (σ := σ) (R := R) (v := fun k ↦ X k j)) i

/-- For a matrix-valued map `f : Matrix ι d R → Matrix ι d' R` over a commutative ring `R`,
`Function.IsPermEquivariant f` is equivalent to commutation with left multiplication by row
permutation matrices `σ.permMatrix R`. -/
theorem isPermEquivariant_iff_permMatrix_mul {d d' R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {f : Matrix ι d R → Matrix ι d' R} :
    IsPermEquivariant f ↔
      ∀ (σ : Equiv.Perm ι) (X : Matrix ι d R),
        f (σ.permMatrix R * X) = σ.permMatrix R * f X := by
  simp only [permMatrix_mul_eq_comp]
  rfl

/-! #### Tokenwise maps (`vmap`) -/

/-- Applying a single-token map `g : α → β` independently to every token of a sequence
`x : ι → α`. -/
def tokenwiseMap (g : α → β) (x : ι → α) : ι → β := fun i ↦ g (x i)

lemma tokenwiseMap_def (g : α → β) (x : ι → α) : tokenwiseMap g x = fun i ↦ g (x i) := rfl

@[simp, grind =]
lemma tokenwiseMap_apply (g : α → β) (x : ι → α) (i : ι) : tokenwiseMap g x i = g (x i) := rfl

@[simp]
lemma tokenwiseMap_id : tokenwiseMap (ι := ι) (id : α → α) = id := rfl

lemma tokenwiseMap_comp (h : β → γ) (g : α → β) :
    tokenwiseMap (ι := ι) (h ∘ g) = tokenwiseMap h ∘ tokenwiseMap g := rfl

/-- Every tokenwise map `tokenwiseMap g` is permutation-equivariant. -/
theorem isPermEquivariant_tokenwiseMap (g : α → β) :
    IsPermEquivariant (tokenwiseMap (ι := ι) g) := fun _ _ ↦ rfl

/-- Applying a tokenwise map `g : α × β → γ × δ` to each aligned token pair `(x i, y i)` yields
a pair permutation-equivariant map. -/
theorem isPairPermEquivariant_tokenwiseProd (g : α × β → γ × δ) :
    IsPairPermEquivariant (fun p : (ι → α) × (ι → β) ↦
      (fun i ↦ (g (p.1 i, p.2 i)).1, fun i ↦ (g (p.1 i, p.2 i)).2)) := fun _ _ _ ↦ rfl

/-- If `g : E → F` is `ContDiff 𝕜 n`, then the tokenwise map `tokenwiseMap g : (ι → E) → (ι → F)`
on a finite index type `ι` is also `ContDiff 𝕜 n`. -/
theorem contDiff_tokenwiseMap {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {n : WithTop ℕ∞} {g : E → F} (hg : ContDiff 𝕜 n g) :
    ContDiff 𝕜 n (tokenwiseMap (ι := ι) g) :=
  contDiff_pi.mpr fun i ↦ hg.comp (contDiff_apply 𝕜 (fun _ : ι ↦ E) i)

/-! #### Identical-token indistinguishability obstruction -/

private lemma comp_swap_eq_self [DecidableEq ι] {x : ι → α} {i j : ι} (hij : x i = x j) :
    x ∘ Equiv.swap i j = x := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij]
    · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- *Identical-token indistinguishability*: a permutation-equivariant map `f` assigns identical
outputs to any two token indices carrying identical inputs. -/
theorem IsPermEquivariant.apply_eq_of_eq {f : (ι → α) → (ι → β)} (hf : IsPermEquivariant f)
    {x : ι → α} {i j : ι} (hij : x i = x j) : f x i = f x j := by
  classical
  have hfeq := hf (Equiv.swap i j) x
  rw [comp_swap_eq_self hij] at hfeq
  simpa using congr_fun hfeq i

/-- *Pair identical-token indistinguishability*: a pair permutation-equivariant map `f` assigns
identical output pairs to any two token indices carrying identical input pairs. -/
theorem IsPairPermEquivariant.apply_eq_of_eq {f : (ι → α) × (ι → β) → (ι → γ) × (ι → δ)}
    (hf : IsPairPermEquivariant f) {x : ι → α} {y : ι → β} {i j : ι}
    (hx : x i = x j) (hy : y i = y j) :
    (f (x, y)).1 i = (f (x, y)).1 j ∧ (f (x, y)).2 i = (f (x, y)).2 j := by
  classical
  have hfeq := hf (Equiv.swap i j) x y
  rw [comp_swap_eq_self hx, comp_swap_eq_self hy] at hfeq
  exact ⟨by simpa using congr_fun (congr_arg Prod.fst hfeq) i,
    by simpa using congr_fun (congr_arg Prod.snd hfeq) i⟩

/-- Any permutation-equivariant map sends a constant token sequence to a constant token
sequence. -/
theorem IsPermEquivariant.const_of_const {f : (ι → α) → (ι → β)} (hf : IsPermEquivariant f)
    (c : α) (i j : ι) : f (fun _ ↦ c) i = f (fun _ ↦ c) j :=
  hf.apply_eq_of_eq rfl

end PermEquivariance

/-! ### 2. Alternating additive coupling blocks and leapfrog chains -/

section CouplingBlocks

variable {α β : Type*}

/-- Upper additive coupling block `(x, y) ↦ (x, y + T x)` on `α × β`. -/
def upperCoupling [Add β] (T : α → β) (p : α × β) : α × β := (p.1, p.2 + T p.1)

/-- Lower additive coupling block `(x, y) ↦ (x + T y, y)` on `α × β`. -/
def lowerCoupling [Add α] (T : β → α) (p : α × β) : α × β := (p.1 + T p.2, p.2)

lemma upperCoupling_def [Add β] (T : α → β) (p : α × β) :
    upperCoupling T p = (p.1, p.2 + T p.1) := rfl

lemma lowerCoupling_def [Add α] (T : β → α) (p : α × β) :
    lowerCoupling T p = (p.1 + T p.2, p.2) := rfl

@[simp, grind =]
lemma upperCoupling_apply [Add β] (T : α → β) (a : α) (b : β) :
    upperCoupling T (a, b) = (a, b + T a) := rfl

@[simp, grind =]
lemma upperCoupling_fst [Add β] (T : α → β) (p : α × β) : (upperCoupling T p).1 = p.1 := rfl

@[simp, grind =]
lemma upperCoupling_snd [Add β] (T : α → β) (p : α × β) :
    (upperCoupling T p).2 = p.2 + T p.1 := rfl

@[simp, grind =]
lemma lowerCoupling_apply [Add α] (T : β → α) (a : α) (b : β) :
    lowerCoupling T (a, b) = (a + T b, b) := rfl

@[simp, grind =]
lemma lowerCoupling_fst [Add α] (T : β → α) (p : α × β) :
    (lowerCoupling T p).1 = p.1 + T p.2 := rfl

@[simp, grind =]
lemma lowerCoupling_snd [Add α] (T : β → α) (p : α × β) : (lowerCoupling T p).2 = p.2 := rfl

/-- Explicit invertible equivalence for an upper additive coupling block `(x, y) ↦ (x, y + T x)`
with inverse `(x, y) ↦ (x, y - T x)`. -/
def upperCouplingEquiv [AddGroup β] (T : α → β) : (α × β) ≃ (α × β) where
  toFun := upperCoupling T
  invFun p := (p.1, p.2 - T p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- Explicit invertible equivalence for a lower additive coupling block `(x, y) ↦ (x + T y, y)`
with inverse `(x, y) ↦ (x - T y, y)`. -/
def lowerCouplingEquiv [AddGroup α] (T : β → α) : (α × β) ≃ (α × β) where
  toFun := lowerCoupling T
  invFun p := (p.1 - T p.2, p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

@[simp, grind =]
lemma upperCouplingEquiv_apply [AddGroup β] (T : α → β) (p : α × β) :
    upperCouplingEquiv T p = upperCoupling T p := rfl

@[simp, grind =]
lemma upperCouplingEquiv_symm_apply [AddGroup β] (T : α → β) (p : α × β) :
    (upperCouplingEquiv T).symm p = (p.1, p.2 - T p.1) := rfl

@[simp, grind =]
lemma lowerCouplingEquiv_apply [AddGroup α] (T : β → α) (p : α × β) :
    lowerCouplingEquiv T p = lowerCoupling T p := rfl

@[simp, grind =]
lemma lowerCouplingEquiv_symm_apply [AddGroup α] (T : β → α) (p : α × β) :
    (lowerCouplingEquiv T).symm p = (p.1 - T p.2, p.2) := rfl

/-- Every upper additive coupling block on `α × β` with `[AddGroup β]` is bijective. -/
theorem upperCoupling_bijective [AddGroup β] (T : α → β) : Bijective (upperCoupling T) :=
  (upperCouplingEquiv T).bijective

/-- Every lower additive coupling block on `α × β` with `[AddGroup α]` is bijective. -/
theorem lowerCoupling_bijective [AddGroup α] (T : β → α) : Bijective (lowerCoupling T) :=
  (lowerCouplingEquiv T).bijective

/-- Finite composition (left-to-right fold) of upper (`Sum.inl`) and lower (`Sum.inr`) additive
coupling blocks on `α × β`. -/
def leapfrogChain [Add α] [Add β] : List ((α → β) ⊕ (β → α)) → α × β → α × β
  | [], p => p
  | Sum.inl T :: bs, p => leapfrogChain bs (upperCoupling T p)
  | Sum.inr T :: bs, p => leapfrogChain bs (lowerCoupling T p)

lemma leapfrogChain_def [Add α] [Add β] (bs : List ((α → β) ⊕ (β → α))) (p : α × β) :
    leapfrogChain bs p =
      bs.foldl
        (fun q b ↦ Sum.elim (fun T ↦ upperCoupling T q) (fun T ↦ lowerCoupling T q) b) p := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => cases b with | inl T => exact ih _ | inr T => exact ih _

@[simp, grind =]
lemma leapfrogChain_nil [Add α] [Add β] (p : α × β) :
    leapfrogChain ([] : List ((α → β) ⊕ (β → α))) p = p := rfl

@[simp, grind =]
lemma leapfrogChain_cons_inl [Add α] [Add β] (T : α → β) (bs : List ((α → β) ⊕ (β → α)))
    (p : α × β) : leapfrogChain (Sum.inl T :: bs) p = leapfrogChain bs (upperCoupling T p) := rfl

@[simp, grind =]
lemma leapfrogChain_cons_inr [Add α] [Add β] (T : β → α) (bs : List ((α → β) ⊕ (β → α)))
    (p : α × β) : leapfrogChain (Sum.inr T :: bs) p = leapfrogChain bs (lowerCoupling T p) := rfl

lemma leapfrogChain_append [Add α] [Add β] (bs₁ bs₂ : List ((α → β) ⊕ (β → α))) (p : α × β) :
    leapfrogChain (bs₁ ++ bs₂) p = leapfrogChain bs₂ (leapfrogChain bs₁ p) := by
  induction bs₁ generalizing p with
  | nil => rfl
  | cons b bs₁ ih => cases b with | inl T => exact ih _ | inr T => exact ih _

/-- Explicit invertible equivalence for a finite chain of upper and lower additive coupling blocks
on `α × β`. -/
def leapfrogChainEquiv [AddGroup α] [AddGroup β] :
    List ((α → β) ⊕ (β → α)) → (α × β) ≃ (α × β)
  | [] => Equiv.refl _
  | Sum.inl T :: bs => (upperCouplingEquiv T).trans (leapfrogChainEquiv bs)
  | Sum.inr T :: bs => (lowerCouplingEquiv T).trans (leapfrogChainEquiv bs)

@[simp, grind =]
lemma leapfrogChainEquiv_apply [AddGroup α] [AddGroup β] (bs : List ((α → β) ⊕ (β → α)))
    (p : α × β) : leapfrogChainEquiv bs p = leapfrogChain bs p := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => cases b with | inl T => exact ih _ | inr T => exact ih _

@[simp]
lemma leapfrogChainEquiv_symm_nil [AddGroup α] [AddGroup β] :
    (leapfrogChainEquiv ([] : List ((α → β) ⊕ (β → α)))).symm = Equiv.refl _ := rfl

@[simp]
lemma leapfrogChainEquiv_symm_cons_inl [AddGroup α] [AddGroup β] (T : α → β)
    (bs : List ((α → β) ⊕ (β → α))) (p : α × β) :
    (leapfrogChainEquiv (Sum.inl T :: bs)).symm p =
      (upperCouplingEquiv T).symm ((leapfrogChainEquiv bs).symm p) := rfl

@[simp]
lemma leapfrogChainEquiv_symm_cons_inr [AddGroup α] [AddGroup β] (T : β → α)
    (bs : List ((α → β) ⊕ (β → α))) (p : α × β) :
    (leapfrogChainEquiv (Sum.inr T :: bs)).symm p =
      (lowerCouplingEquiv T).symm ((leapfrogChainEquiv bs).symm p) := rfl

/-- Every finite chain of additive coupling blocks on `α × β` with `[AddGroup α] [AddGroup β]` is
bijective. -/
theorem leapfrogChain_bijective [AddGroup α] [AddGroup β] (bs : List ((α → β) ⊕ (β → α))) :
    Bijective (leapfrogChain bs) := by
  have heq : leapfrogChain bs = leapfrogChainEquiv bs :=
    funext fun p ↦ (leapfrogChainEquiv_apply bs p).symm
  rw [heq]
  exact (leapfrogChainEquiv bs).bijective

section SmoothCoupling

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- An upper additive coupling block preserves `ContDiff 𝕜 n` regularity. -/
theorem ContDiff.upperCoupling {n : WithTop ℕ∞} {T : E → F} (hT : ContDiff 𝕜 n T) :
    ContDiff 𝕜 n (upperCoupling T) :=
  contDiff_fst.prodMk (contDiff_snd.add (hT.comp contDiff_fst))

/-- A lower additive coupling block preserves `ContDiff 𝕜 n` regularity. -/
theorem ContDiff.lowerCoupling {n : WithTop ℕ∞} {T : F → E} (hT : ContDiff 𝕜 n T) :
    ContDiff 𝕜 n (lowerCoupling T) :=
  (contDiff_fst.add (hT.comp contDiff_snd)).prodMk contDiff_snd

/-- The inverse of an upper additive coupling block preserves `ContDiff 𝕜 n` regularity. -/
theorem ContDiff.upperCouplingEquiv_symm {n : WithTop ℕ∞} {T : E → F} (hT : ContDiff 𝕜 n T) :
    ContDiff 𝕜 n (upperCouplingEquiv T).symm :=
  contDiff_fst.prodMk (contDiff_snd.sub (hT.comp contDiff_fst))

/-- The inverse of a lower additive coupling block preserves `ContDiff 𝕜 n` regularity. -/
theorem ContDiff.lowerCouplingEquiv_symm {n : WithTop ℕ∞} {T : F → E} (hT : ContDiff 𝕜 n T) :
    ContDiff 𝕜 n (lowerCouplingEquiv T).symm :=
  (contDiff_fst.sub (hT.comp contDiff_snd)).prodMk contDiff_snd

/-- A finite chain of `ContDiff 𝕜 n` upper and lower additive coupling blocks is `ContDiff 𝕜 n`. -/
theorem contDiff_leapfrogChain {n : WithTop ℕ∞} {bs : List ((E → F) ⊕ (F → E))}
    (hbs : ∀ b ∈ bs, b.elim (ContDiff 𝕜 n) (ContDiff 𝕜 n)) :
    ContDiff 𝕜 n (leapfrogChain bs) := by
  induction bs with
  | nil => exact contDiff_id
  | cons b bs ih =>
    have hbs' : ∀ b' ∈ bs, b'.elim (ContDiff 𝕜 n) (ContDiff 𝕜 n) :=
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    have hb := hbs b List.mem_cons_self
    cases b with
    | inl T => exact (ih hbs').comp (ContDiff.upperCoupling hb)
    | inr T => exact (ih hbs').comp (ContDiff.lowerCoupling hb)

/-- The inverse of a finite chain of `ContDiff 𝕜 n` additive coupling blocks is `ContDiff 𝕜 n`. -/
theorem contDiff_leapfrogChainEquiv_symm {n : WithTop ℕ∞} {bs : List ((E → F) ⊕ (F → E))}
    (hbs : ∀ b ∈ bs, b.elim (ContDiff 𝕜 n) (ContDiff 𝕜 n)) :
    ContDiff 𝕜 n (leapfrogChainEquiv bs).symm := by
  induction bs with
  | nil => exact contDiff_id
  | cons b bs ih =>
    have hbs' : ∀ b' ∈ bs, b'.elim (ContDiff 𝕜 n) (ContDiff 𝕜 n) :=
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    have hb := hbs b List.mem_cons_self
    cases b with
    | inl T => exact (ContDiff.upperCouplingEquiv_symm hb).comp (ih hbs')
    | inr T => exact (ContDiff.lowerCouplingEquiv_symm hb).comp (ih hbs')

end SmoothCoupling

section EquivariantCoupling

variable {ι : Type*}

/-- An upper additive coupling block built from a permutation-equivariant coupling map `T` is
pair permutation-equivariant. -/
theorem IsPermEquivariant.upperCoupling [Add β] {T : (ι → α) → (ι → β)}
    (hT : IsPermEquivariant T) : IsPairPermEquivariant (upperCoupling T) := fun σ x y ↦ by
  ext i
  · rfl
  · exact congr_arg (y (σ i) + ·) (congr_fun (hT σ x) i)

/-- A lower additive coupling block built from a permutation-equivariant coupling map `T` is
pair permutation-equivariant. -/
theorem IsPermEquivariant.lowerCoupling [Add α] {T : (ι → β) → (ι → α)}
    (hT : IsPermEquivariant T) : IsPairPermEquivariant (lowerCoupling T) := fun σ x y ↦ by
  ext i
  · exact congr_arg (x (σ i) + ·) (congr_fun (hT σ y) i)
  · rfl

/-- The inverse of a permutation-equivariant upper additive coupling block is pair
permutation-equivariant. -/
theorem IsPermEquivariant.upperCouplingEquiv_symm [AddGroup β] {T : (ι → α) → (ι → β)}
    (hT : IsPermEquivariant T) :
    IsPairPermEquivariant (upperCouplingEquiv T).symm := fun σ x y ↦ by
  ext i
  · rfl
  · exact congr_arg (y (σ i) - ·) (congr_fun (hT σ x) i)

/-- The inverse of a permutation-equivariant lower additive coupling block is pair
permutation-equivariant. -/
theorem IsPermEquivariant.lowerCouplingEquiv_symm [AddGroup α] {T : (ι → β) → (ι → α)}
    (hT : IsPermEquivariant T) :
    IsPairPermEquivariant (lowerCouplingEquiv T).symm := fun σ x y ↦ by
  ext i
  · exact congr_arg (x (σ i) - ·) (congr_fun (hT σ y) i)
  · rfl

/-- Any finite chain of permutation-equivariant upper and lower additive coupling blocks is pair
permutation-equivariant. -/
theorem isPairPermEquivariant_leapfrogChain [Add α] [Add β]
    {bs : List (((ι → α) → (ι → β)) ⊕ ((ι → β) → (ι → α)))}
    (hbs : ∀ b ∈ bs, b.elim IsPermEquivariant IsPermEquivariant) :
    IsPairPermEquivariant (leapfrogChain bs) := by
  induction bs with
  | nil => exact isPairPermEquivariant_id
  | cons b bs ih =>
    have hbs' : ∀ b' ∈ bs, b'.elim IsPermEquivariant IsPermEquivariant :=
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    have hb := hbs b List.mem_cons_self
    cases b with
    | inl T => exact (ih hbs').comp (IsPermEquivariant.upperCoupling hb)
    | inr T => exact (ih hbs').comp (IsPermEquivariant.lowerCoupling hb)

/-- The inverse of a finite chain of permutation-equivariant additive coupling blocks is pair
permutation-equivariant. -/
theorem isPairPermEquivariant_leapfrogChainEquiv_symm [AddGroup α] [AddGroup β]
    {bs : List (((ι → α) → (ι → β)) ⊕ ((ι → β) → (ι → α)))}
    (hbs : ∀ b ∈ bs, b.elim IsPermEquivariant IsPermEquivariant) :
    IsPairPermEquivariant (leapfrogChainEquiv bs).symm := by
  induction bs with
  | nil => exact isPairPermEquivariant_id
  | cons b bs ih =>
    have hbs' : ∀ b' ∈ bs, b'.elim IsPermEquivariant IsPermEquivariant :=
      fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
    have hb := hbs b List.mem_cons_self
    cases b with
    | inl T => exact (IsPermEquivariant.upperCouplingEquiv_symm hb).comp (ih hbs')
    | inr T => exact (IsPermEquivariant.lowerCouplingEquiv_symm hb).comp (ih hbs')

end EquivariantCoupling

end CouplingBlocks

/-! ### 3. Scaled dot-product self-attention and multi-head attention -/

section SelfAttention

variable {ι d dk dv : Type*} [Fintype d] [Fintype dk]

/-- Scaled dot-product attention score between query token `i` and key token `j` for token matrix
`X : ι → d → ℝ`, query/key projection matrices `WQ WK : d → dk → ℝ`, and scalar factor `scale`. -/
noncomputable def attentionScore (WQ WK : d → dk → ℝ) (scale : ℝ) (X : ι → d → ℝ) (i j : ι) : ℝ :=
  scale * ∑ k : dk, (∑ r : d, X i r * WQ r k) * (∑ r : d, X j r * WK r k)

lemma attentionScore_def (WQ WK : d → dk → ℝ) (scale : ℝ) (X : ι → d → ℝ) (i j : ι) :
    attentionScore WQ WK scale X i j =
      scale * ∑ k : dk, (∑ r : d, X i r * WQ r k) * (∑ r : d, X j r * WK r k) := rfl

/-- Permuting input token rows by `σ` permutes both arguments of `attentionScore` by `σ`. -/
theorem attentionScore_comp_perm (WQ WK : d → dk → ℝ) (scale : ℝ) (σ : Equiv.Perm ι)
    (X : ι → d → ℝ) (i j : ι) :
    attentionScore WQ WK scale (X ∘ σ) i j = attentionScore WQ WK scale X (σ i) (σ j) := rfl

section FintypeTokens

variable [Fintype ι]

/-- Softmax-normalized attention weight assigned by query token `i` to key token `j`, defined via
`Finset.softmax` over `Finset.univ`. -/
noncomputable def attentionWeight (WQ WK : d → dk → ℝ) (scale : ℝ) (X : ι → d → ℝ) (i j : ι) : ℝ :=
  Finset.univ.softmax (fun j' ↦ attentionScore WQ WK scale X i j') j

/-- Single-head scaled dot-product self-attention layer on token matrices `X : ι → d → ℝ`. -/
noncomputable def selfAttention (WQ WK : d → dk → ℝ) (WV : d → dv → ℝ) (scale : ℝ)
    (X : ι → d → ℝ) : ι → dv → ℝ :=
  fun i l ↦ ∑ j : ι, attentionWeight WQ WK scale X i j * (∑ r : d, X j r * WV r l)

/-- Multi-head scaled dot-product self-attention layer summing projected outputs over a finite head
index type `H`. -/
noncomputable def multiHeadAttention {H dout : Type*} [Fintype H] [Fintype dv]
    (WQ WK : H → d → dk → ℝ) (WV : H → d → dv → ℝ) (WO : H → dv → dout → ℝ) (scale : H → ℝ)
    (X : ι → d → ℝ) : ι → dout → ℝ :=
  fun i m ↦ ∑ h : H, ∑ l : dv, selfAttention (WQ h) (WK h) (WV h) (scale h) X i l * WO h l m

lemma attentionWeight_def (WQ WK : d → dk → ℝ) (scale : ℝ) (X : ι → d → ℝ) (i j : ι) :
    attentionWeight WQ WK scale X i j =
      Finset.univ.softmax (fun j' ↦ attentionScore WQ WK scale X i j') j := rfl

lemma selfAttention_def (WQ WK : d → dk → ℝ) (WV : d → dv → ℝ) (scale : ℝ) (X : ι → d → ℝ) :
    selfAttention WQ WK WV scale X =
      fun i l ↦ ∑ j : ι, attentionWeight WQ WK scale X i j * (∑ r : d, X j r * WV r l) := rfl

lemma selfAttention_apply (WQ WK : d → dk → ℝ) (WV : d → dv → ℝ) (scale : ℝ) (X : ι → d → ℝ)
    (i : ι) (l : dv) :
    selfAttention WQ WK WV scale X i l =
      ∑ j : ι, attentionWeight WQ WK scale X i j * (∑ r : d, X j r * WV r l) := rfl

lemma multiHeadAttention_def {H dout : Type*} [Fintype H] [Fintype dv]
    (WQ WK : H → d → dk → ℝ) (WV : H → d → dv → ℝ) (WO : H → dv → dout → ℝ) (scale : H → ℝ)
    (X : ι → d → ℝ) :
    multiHeadAttention WQ WK WV WO scale X =
      fun i m ↦
        ∑ h : H, ∑ l : dv, selfAttention (WQ h) (WK h) (WV h) (scale h) X i l * WO h l m := rfl

lemma multiHeadAttention_apply {H dout : Type*} [Fintype H] [Fintype dv]
    (WQ WK : H → d → dk → ℝ) (WV : H → d → dv → ℝ) (WO : H → dv → dout → ℝ) (scale : H → ℝ)
    (X : ι → d → ℝ) (i : ι) (m : dout) :
    multiHeadAttention WQ WK WV WO scale X i m =
      ∑ h : H, ∑ l : dv, selfAttention (WQ h) (WK h) (WV h) (scale h) X i l * WO h l m := rfl

/-- Permuting input token rows by `σ` permutes both arguments of `attentionWeight` by `σ`. -/
theorem attentionWeight_comp_perm (WQ WK : d → dk → ℝ) (scale : ℝ) (σ : Equiv.Perm ι)
    (X : ι → d → ℝ) (i j : ι) :
    attentionWeight WQ WK scale (X ∘ σ) i j = attentionWeight WQ WK scale X (σ i) (σ j) := by
  simp only [attentionWeight_def, Finset.softmax_apply, attentionScore_comp_perm]
  congr 1
  exact Equiv.sum_comp σ fun j' ↦ Real.exp (attentionScore WQ WK scale X (σ i) j')

/-- Attention weights are nonnegative for all inputs and token pairs. -/
theorem attentionWeight_nonneg (WQ WK : d → dk → ℝ) (scale : ℝ) (X : ι → d → ℝ) (i j : ι) :
    0 ≤ attentionWeight WQ WK scale X i j :=
  Finset.univ.softmax_nonneg _ j

/-- On any nonempty token index set `ι`, every attention weight is strictly positive. -/
theorem attentionWeight_pos [Nonempty ι] (WQ WK : d → dk → ℝ) (scale : ℝ) (X : ι → d → ℝ)
    (i j : ι) : 0 < attentionWeight WQ WK scale X i j :=
  Finset.univ.softmax_pos Finset.univ_nonempty _ j

/-- On any nonempty token index set `ι`, the attention weights for each query token `i` sum
to `1`. -/
@[simp, grind =]
theorem sum_attentionWeight_eq_one [Nonempty ι] (WQ WK : d → dk → ℝ) (scale : ℝ) (X : ι → d → ℝ)
    (i : ι) : ∑ j : ι, attentionWeight WQ WK scale X i j = 1 :=
  Finset.sum_softmax Finset.univ_nonempty _

/-- Scaled dot-product self-attention is permutation-equivariant in the token index `ι`. -/
theorem isPermEquivariant_selfAttention (WQ WK : d → dk → ℝ) (WV : d → dv → ℝ) (scale : ℝ) :
    IsPermEquivariant (selfAttention (ι := ι) WQ WK WV scale) := fun σ X ↦ by
  ext i l
  simp only [selfAttention_apply, comp_apply, attentionWeight_comp_perm]
  exact Equiv.sum_comp σ
    fun j ↦ attentionWeight WQ WK scale X (σ i) j * ∑ r : d, X j r * WV r l

private lemma contDiff_coord (i : ι) (r : d) : ContDiff ℝ ⊤ (fun X : ι → d → ℝ ↦ X i r) :=
  (contDiff_apply ℝ (fun _ : d ↦ ℝ) r).comp (contDiff_apply ℝ (fun _ : ι ↦ d → ℝ) i)

/-- Every attention score `(X ↦ attentionScore WQ WK scale X i j)` is `ContDiff ℝ ⊤`. -/
theorem contDiff_attentionScore (WQ WK : d → dk → ℝ) (scale : ℝ) (i j : ι) :
    ContDiff ℝ ⊤ (fun X : ι → d → ℝ ↦ attentionScore WQ WK scale X i j) := by
  simp_rw [attentionScore_def]
  refine contDiff_const.mul (ContDiff.sum fun k _ ↦ ?_)
  exact (ContDiff.sum fun r _ ↦ (contDiff_coord i r).mul contDiff_const).mul
    (ContDiff.sum fun r _ ↦ (contDiff_coord j r).mul contDiff_const)

/-- On a nonempty finite token set `ι`, every attention weight
`(X ↦ attentionWeight WQ WK scale X i j)` is `ContDiff ℝ ⊤`. -/
theorem contDiff_attentionWeight [Nonempty ι] (WQ WK : d → dk → ℝ) (scale : ℝ) (i j : ι) :
    ContDiff ℝ ⊤ (fun X : ι → d → ℝ ↦ attentionWeight WQ WK scale X i j) := by
  simp_rw [attentionWeight_def, Finset.softmax_apply]
  refine (contDiff_attentionScore WQ WK scale i j).exp.div
    (ContDiff.sum fun j' _ ↦ (contDiff_attentionScore WQ WK scale i j').exp) fun _ ↦ ?_
  exact (Finset.sum_exp_pos Finset.univ Finset.univ_nonempty _).ne'

/-- On a nonempty finite token set `ι` and finite feature spaces `d, dk, dv`, scaled dot-product
self-attention is globally `ContDiff ℝ ⊤`. -/
theorem contDiff_selfAttention [Nonempty ι] [Fintype dv] (WQ WK : d → dk → ℝ) (WV : d → dv → ℝ)
    (scale : ℝ) : ContDiff ℝ ⊤ (selfAttention (ι := ι) WQ WK WV scale) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun l ↦ ?_
  simp_rw [selfAttention_apply]
  refine ContDiff.sum fun j _ ↦ ?_
  exact (contDiff_attentionWeight WQ WK scale i j).mul
    (ContDiff.sum fun r _ ↦ (contDiff_coord j r).mul contDiff_const)

/-- Multi-head scaled dot-product self-attention is permutation-equivariant in the token index
`ι`. -/
theorem isPermEquivariant_multiHeadAttention {H dout : Type*} [Fintype H] [Fintype dv]
    (WQ WK : H → d → dk → ℝ) (WV : H → d → dv → ℝ) (WO : H → dv → dout → ℝ) (scale : H → ℝ) :
    IsPermEquivariant (multiHeadAttention (ι := ι) WQ WK WV WO scale) := fun σ X ↦ by
  ext i m
  simp only [multiHeadAttention_apply, comp_apply]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [isPermEquivariant_selfAttention (ι := ι) (WQ h) (WK h) (WV h) (scale h) σ X]
  rfl

/-- On a nonempty finite token set `ι` and finite head/feature spaces, multi-head self-attention
is globally `ContDiff ℝ ⊤`. -/
theorem contDiff_multiHeadAttention {H dout : Type*} [Nonempty ι] [Fintype H] [Fintype dv]
    [Fintype dout] (WQ WK : H → d → dk → ℝ) (WV : H → d → dv → ℝ) (WO : H → dv → dout → ℝ)
    (scale : H → ℝ) : ContDiff ℝ ⊤ (multiHeadAttention (ι := ι) WQ WK WV WO scale) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun m ↦ ?_
  simp_rw [multiHeadAttention_apply]
  refine ContDiff.sum fun h _ ↦ ContDiff.sum fun l _ ↦ ?_
  have hhead :
      ContDiff ℝ ⊤ (fun X : ι → d → ℝ ↦ selfAttention (WQ h) (WK h) (WV h) (scale h) X i l) :=
    (contDiff_apply ℝ (fun _ : dv ↦ ℝ) l).comp
      ((contDiff_apply ℝ (fun _ : ι ↦ dv → ℝ) i).comp
        (contDiff_selfAttention (WQ h) (WK h) (WV h) (scale h)))
  exact hhead.mul contDiff_const

end FintypeTokens

end SelfAttention

/-! ### 4. Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

/-- Positive witness on `Fin 2 → Fin 2 → ℝ`: single-head self-attention is permutation-equivariant
and cannot separate identical tokens (`X 0 = X 1`). -/
theorem selfAttention_fin2_isPermEquivariant_and_indistinguishable
    (WQ WK WV : Fin 2 → Fin 2 → ℝ) (scale : ℝ) :
    IsPermEquivariant (selfAttention (ι := Fin 2) WQ WK WV scale) ∧
      ∀ X : Fin 2 → Fin 2 → ℝ, X 0 = X 1 →
        selfAttention WQ WK WV scale X 0 = selfAttention WQ WK WV scale X 1 :=
  ⟨isPermEquivariant_selfAttention WQ WK WV scale,
    fun _ hX ↦ (isPermEquivariant_selfAttention WQ WK WV scale).apply_eq_of_eq hX⟩

/-- Positional linear scaling layer on `Fin 2 → Fin 1 → ℝ` multiplying token `i` by `i + 1`. -/
def positionalScaleFinTwo (X : Fin 2 → Fin 1 → ℝ) : Fin 2 → Fin 1 → ℝ :=
  fun i k ↦ ((i.val : ℝ) + 1) * X i k

lemma positionalScaleFinTwo_def (X : Fin 2 → Fin 1 → ℝ) :
    positionalScaleFinTwo X = fun i k ↦ ((i.val : ℝ) + 1) * X i k := rfl

@[simp, grind =]
lemma positionalScaleFinTwo_apply (X : Fin 2 → Fin 1 → ℝ) (i : Fin 2) (k : Fin 1) :
    positionalScaleFinTwo X i k = ((i.val : ℝ) + 1) * X i k := rfl

/-- `positionalScaleFinTwo` separates the constant token input `fun _ _ ↦ 1` at indices `0` and
`1`. -/
theorem positionalScaleFinTwo_separates_const_one :
    positionalScaleFinTwo (fun _ _ ↦ 1) 0 ≠ positionalScaleFinTwo (fun _ _ ↦ 1) 1 := by
  intro h
  have h0 := congr_fun h 0
  norm_num [positionalScaleFinTwo_apply] at h0

/-- Negative witness on `Fin 2 → Fin 1 → ℝ`: the positional scaling layer `positionalScaleFinTwo`
is not permutation-equivariant. -/
theorem not_isPermEquivariant_positionalScaleFinTwo :
    ¬ IsPermEquivariant positionalScaleFinTwo :=
  fun heq ↦ positionalScaleFinTwo_separates_const_one (heq.apply_eq_of_eq rfl)

/-- Positive witness for `IsPermInvariant` on `Fin 2 → ℝ` via token summation. -/
theorem exists_isPermInvariant_fin2 : ∃ f : (Fin 2 → ℝ) → ℝ, IsPermInvariant f :=
  ⟨fun x ↦ ∑ i : Fin 2, x i, fun σ x ↦ Equiv.sum_comp σ x⟩

/-- Negative witness for `IsPermInvariant` on `Fin 2 → ℝ` via projection to coordinate `0`. -/
theorem exists_not_isPermInvariant_fin2 : ∃ f : (Fin 2 → ℝ) → ℝ, ¬ IsPermInvariant f := by
  refine ⟨fun x ↦ x 0, fun h ↦ ?_⟩
  have hswap := h (Equiv.swap (0 : Fin 2) 1) (fun i ↦ (i.val : ℝ))
  norm_num [Equiv.swap_apply_left] at hswap

/-- Positive witness for `IsPairPermEquivariant` on `(Fin 2 → ℝ) × (Fin 2 → ℝ)` via an upper
coupling block. -/
theorem exists_isPairPermEquivariant_fin2 :
    ∃ f : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ), IsPairPermEquivariant f :=
  ⟨upperCoupling id, isPermEquivariant_id.upperCoupling⟩

/-- Negative witness for `IsPairPermEquivariant` on `(Fin 2 → ℝ) × (Fin 2 → ℝ)` via positional
scaling in the first component. -/
theorem exists_not_isPairPermEquivariant_fin2 :
    ∃ f : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ), ¬ IsPairPermEquivariant f := by
  refine ⟨fun p ↦ (fun i ↦ ((i.val : ℝ) + 1) * p.1 i, p.2), fun hf ↦ ?_⟩
  have hsep := (hf.apply_eq_of_eq (x := fun _ ↦ (1 : ℝ)) (y := fun _ ↦ (0 : ℝ))
    (i := 0) (j := 1) rfl rfl).1
  norm_num at hsep

end Witnesses

end Function
