module

public import PaperLib.RingTheory.Derivation.LocallyFinite
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Daigle's Polynomial Derivation Lift and Concrete Derivation Witnesses

Over a commutative ring $k$, given a $k$-module $V$ with a basis $b = (b_i)_{i \in \iota}$,
Daigle's polynomial derivation lift embeds $V$ as the homogeneous degree-$1$ forms in the
multivariate polynomial algebra $B = k[X_i : i \in \iota]$ via $b_i \mapsto X_i$
(`MvPolynomial.basisLinearLift`), with homogeneous degree-$1$ linear retraction
`MvPolynomial.linearPartRetract`, and lifts every endomorphism $F \in \mathrm{End}_k(V)$ to the
unique $k$-derivation sending $X_i \mapsto \nu(F(b_i))$ (`MvPolynomial.endToDerivation` and
`MvPolynomial.endToDerivationLieAlgebra`). When $k$ is Noetherian (in particular, a field), this
injective Lie algebra homomorphism $\mathrm{End}_k(V) \hookrightarrow \mathrm{Der}_k(B)$ preserves
and reflects local nilpotency, uniform local nilpotency, local finiteness, and weak local
finiteness for every subset $\Delta \subseteq \mathrm{End}_k(V)$.

Over a field $k$, choosing a basis of any $k$-vector space $V$ yields coordinate-free existence
theorems for any polynomial algebra $k[X_i : i \in \iota]$ with $|\iota| = \mathrm{rank}_k(V)$ or
any commutative polynomial $k$-algebra $B \cong k[X_i : i \in \iota]$ with
$\mathrm{trdeg}_k(B) = \mathrm{rank}_k(V)$. We also record concrete positive and negative
witnesses on $\mathbb{Q}[X_n : n \in \mathbb{N}]$ separating uniform local nilpotency, local
finiteness, and local nilpotency of derivations.

## Main declarations

- `MvPolynomial.basisLinearLift`, `MvPolynomial.linearPartRetract`,
  `MvPolynomial.basisLinearLift_injective`, `MvPolynomial.adjoin_range_basisLinearLift`:
  Daigle's homogeneous linear embedding $V \hookrightarrow k[X_i : i \in \iota]$, its degree-$1$
  retraction, injectivity, and algebra generation.
- `MvPolynomial.endToDerivation`, `MvPolynomial.endToDerivationLieAlgebra`,
  `MvPolynomial.endToDerivation_injective`, `MvPolynomial.endToDerivationLieAlgebra_injective`:
  Daigle's injective Lie algebra homomorphism into `Derivation` and `TauCeti.derivationLieAlgebra`.
- `MvPolynomial.isLocallyNilpotentSet_endToDerivationLieAlgebra_iff`,
  `MvPolynomial.isUniformlyLocallyNilpotentSet_endToDerivationLieAlgebra_iff`,
  `MvPolynomial.isLocallyFiniteSet_endToDerivationLieAlgebra_iff`,
  `MvPolynomial.isWeaklyLocallyFiniteSet_endToDerivationLieAlgebra_iff`:
  preservation and reflection of all four finiteness/nilpotency properties along Daigle's lift.
- `MvPolynomial.exists_endToDerivationLieAlgebra_of_card_eq_rank`,
  `MvPolynomial.exists_endToDerivationLieAlgebra_of_trdeg_eq_rank`,
  `MvPolynomial.exists_endToDerivationLieAlgebra_of_trdeg_eq_rank'`,
  `MvPolynomial.exists_endToDerivationLieAlgebra_of_algEquiv`,
  `MvPolynomial.exists_endToDerivationLieAlgebra_of_algEquiv'`:
  coordinate-free Daigle existence theorems on polynomial algebras of matching transcendence degree.
- `MvPolynomial.natShiftDerivation`, `MvPolynomial.eulerDerivation`,
  `MvPolynomial.isUniformlyLocallyNilpotentSet_pderiv_rat`,
  `MvPolynomial.isLocallyNilpotentSet_pderiv_rat`,
  `MvPolynomial.isWeaklyLocallyFiniteSet_pderiv_rat`,
  `MvPolynomial.not_isLocallyFiniteSet_shift_rat`,
  `MvPolynomial.isLocallyFinite_eulerDerivation_rat`,
  `MvPolynomial.not_isLocallyNilpotentSet_euler_rat`:
  concrete derivation witnesses on $\mathbb{Q}[X_n : n \in \mathbb{N}]$.

## References

* Michael Chitayat, Daniel Daigle, Andriy Regeta, *Locally finite sets of derivations*,
  arXiv:2606.08677 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

/-! ### 1. Daigle's polynomial derivation lift on a basis -/

section DaigleLift

section LinearEmbedding

variable {k V ι : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]

/-- Daigle's linear embedding $V \to k[X_i : i \in \iota]$ sending a basis vector $b(i)$ to the
indeterminate $X_i$. -/
noncomputable def basisLinearLift (b : Module.Basis ι k V) : V →ₗ[k] MvPolynomial ι k :=
  b.constr k (MvPolynomial.X (R := k))

/-- Explicit definitional unfolding of `MvPolynomial.basisLinearLift`. -/
theorem basisLinearLift_def (b : Module.Basis ι k V) :
    basisLinearLift b = b.constr k (MvPolynomial.X (R := k)) :=
  (rfl)

/-- Evaluation of `MvPolynomial.basisLinearLift` on a basis vector. -/
@[simp, grind =]
theorem basisLinearLift_apply_basis (b : Module.Basis ι k V) (i : ι) :
    basisLinearLift b (b i) = MvPolynomial.X i :=
  b.constr_basis k (MvPolynomial.X (R := k)) i

/-- Homogeneous degree-$1$ retraction $k[X_i : i \in \iota] \to V$ sending $X_i \mapsto b(i)$
and annihilating all monomials of total degree $\ne 1$. -/
noncomputable def linearPartRetract (b : Module.Basis ι k V) : MvPolynomial ι k →ₗ[k] V :=
  (MvPolynomial.basisMonomials ι k).constr k fun s : ι →₀ ℕ ↦
    if s.sum (fun _ e ↦ e) = 1 then s.sum (fun i e ↦ e • b i) else 0

/-- Explicit definitional unfolding of `MvPolynomial.linearPartRetract`. -/
theorem linearPartRetract_def (b : Module.Basis ι k V) :
    linearPartRetract b =
      (MvPolynomial.basisMonomials ι k).constr k fun s : ι →₀ ℕ ↦
        if s.sum (fun _ e ↦ e) = 1 then s.sum (fun i e ↦ e • b i) else 0 :=
  (rfl)

/-- Evaluation of `MvPolynomial.linearPartRetract` on an indeterminate $X_i$. -/
@[simp, grind =]
theorem linearPartRetract_X (b : Module.Basis ι k V) (i : ι) :
    linearPartRetract b (MvPolynomial.X i) = b i := by
  have hX : (MvPolynomial.X i : MvPolynomial ι k) =
      MvPolynomial.basisMonomials ι k (Finsupp.single i 1) := by
    rw [MvPolynomial.coe_basisMonomials]
    rfl
  rw [linearPartRetract_def, hX, Module.Basis.constr_basis]
  have hsum1 : (Finsupp.single i 1).sum (fun _ e ↦ e) = 1 :=
    Finsupp.sum_single_index rfl
  have hsum2 : (Finsupp.single i 1).sum (fun j e ↦ e • b j) = b i := by
    rw [Finsupp.sum_single_index (zero_smul ℕ (b i)), one_smul]
  rw [ite_eq_left hsum1, hsum2]

/-- `MvPolynomial.linearPartRetract b` is a left inverse to `MvPolynomial.basisLinearLift b`. -/
@[simp, grind =]
theorem linearPartRetract_basisLinearLift (b : Module.Basis ι k V) (v : V) :
    linearPartRetract b (basisLinearLift b v) = v := by
  have hlin : (linearPartRetract b).comp (basisLinearLift b) = LinearMap.id := by
    apply b.ext
    intro i
    simp [basisLinearLift_apply_basis, linearPartRetract_X]
  exact LinearMap.congr_fun hlin v

/-- `MvPolynomial.basisLinearLift b` is injective. -/
theorem basisLinearLift_injective (b : Module.Basis ι k V) :
    Function.Injective (basisLinearLift b) :=
  Function.LeftInverse.injective (linearPartRetract_basisLinearLift b)

/-- The range of `MvPolynomial.basisLinearLift b` generates `MvPolynomial ι k` as a $k$-algebra. -/
theorem adjoin_range_basisLinearLift (b : Module.Basis ι k V) :
    Algebra.adjoin k (Set.range (basisLinearLift b)) = ⊤ := by
  rw [eq_top_iff, ← MvPolynomial.adjoin_range_X (R := k) (σ := ι)]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  exact Algebra.subset_adjoin ⟨b i, basisLinearLift_apply_basis b i⟩

end LinearEmbedding

section DerivationLift

variable {k V ι : Type*} [CommRing k] [AddCommGroup V] [Module k V]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Daigle's polynomial derivation lift: a $k$-Lie algebra homomorphism
$\mathrm{End}_k(V) \to \mathrm{Der}_k(k[X_i : i \in \iota])$ sending $F \in \mathrm{End}_k(V)$
to the unique derivation taking $X_i \mapsto \nu(F(b_i))$. -/
noncomputable def endToDerivation (b : Module.Basis ι k V) :
    Module.End k V →ₗ⁅k⁆ Derivation k (MvPolynomial ι k) (MvPolynomial ι k) where
  toFun F := MvPolynomial.mkDerivation k (fun i ↦ basisLinearLift b (F (b i)))
  map_add' F G := by
    apply MvPolynomial.derivation_ext
    intro i
    simp [MvPolynomial.mkDerivation_X, map_add]
  map_smul' c F := by
    apply MvPolynomial.derivation_ext
    intro i
    simp [MvPolynomial.mkDerivation_X, map_smul]
  map_lie' {F G} := by
    let D : Module.End k V → Derivation k (MvPolynomial ι k) (MvPolynomial ι k) :=
      fun H ↦ MvPolynomial.mkDerivation k (fun j ↦ basisLinearLift b (H (b j)))
    have hact : ∀ (H : Module.End k V) (v : V),
        D H (basisLinearLift b v) = basisLinearLift b (H v) := by
      intro H v
      have hlin : (D H).toLinearMap.comp (basisLinearLift b) = (basisLinearLift b).comp H := by
        apply b.ext
        intro j
        simp [D, basisLinearLift_apply_basis, MvPolynomial.mkDerivation_X]
      exact LinearMap.congr_fun hlin v
    apply MvPolynomial.derivation_ext
    intro i
    change D ⁅F, G⁆ (MvPolynomial.X i) = ⁅D F, D G⁆ (MvPolynomial.X i)
    rw [Derivation.commutator_apply]
    simp only [D, MvPolynomial.mkDerivation_X]
    rw [hact F (G (b i)), hact G (F (b i)), ← map_sub]
    rfl

/-- Explicit definitional unfolding of `MvPolynomial.endToDerivation`. -/
theorem endToDerivation_def (b : Module.Basis ι k V) (F : Module.End k V) :
    endToDerivation b F = MvPolynomial.mkDerivation k (fun i ↦ basisLinearLift b (F (b i))) :=
  (rfl)

/-- Evaluation of `MvPolynomial.endToDerivation b F` on `X i`. -/
@[simp, grind =]
theorem endToDerivation_apply_X (b : Module.Basis ι k V) (F : Module.End k V) (i : ι) :
    endToDerivation b F (MvPolynomial.X i) = basisLinearLift b (F (b i)) := by
  rw [endToDerivation_def, MvPolynomial.mkDerivation_X]

/-- Intertwining property of Daigle's lift: `endToDerivation b F` restricts on `basisLinearLift b`
to `F`. -/
@[simp, grind =]
theorem endToDerivation_apply_basisLinearLift (b : Module.Basis ι k V) (F : Module.End k V)
    (v : V) :
    endToDerivation b F (basisLinearLift b v) = basisLinearLift b (F v) := by
  have hlin :
      ((endToDerivation b F : MvPolynomial ι k →ₗ[k] MvPolynomial ι k).comp
        (basisLinearLift b)) = (basisLinearLift b).comp F := by
    apply b.ext
    intro i
    simp [basisLinearLift_apply_basis, endToDerivation_apply_X]
  exact LinearMap.congr_fun hlin v

/-- `MvPolynomial.endToDerivation b` is injective. -/
theorem endToDerivation_injective (b : Module.Basis ι k V) :
    Function.Injective (endToDerivation b) := by
  intro F G hFG
  apply b.ext
  intro i
  apply basisLinearLift_injective b
  have h := congrArg (fun D : Derivation k (MvPolynomial ι k) (MvPolynomial ι k) ↦
    D (MvPolynomial.X i)) hFG
  simpa [endToDerivation_apply_X] using h

/-- Daigle's lift valued in `TauCeti.derivationLieAlgebra k (MvPolynomial ι k)`. -/
noncomputable def endToDerivationLieAlgebra (b : Module.Basis ι k V) :
    Module.End k V →ₗ⁅k⁆ TauCeti.derivationLieAlgebra k (MvPolynomial ι k) :=
  (TauCeti.derivationEquivDerivationLieAlgebra :
    Derivation k (MvPolynomial ι k) (MvPolynomial ι k) ≃ₗ⁅k⁆
      TauCeti.derivationLieAlgebra k (MvPolynomial ι k)).toLieHom.comp (endToDerivation b)

/-- Explicit definitional unfolding of `MvPolynomial.endToDerivationLieAlgebra`. -/
theorem endToDerivationLieAlgebra_def (b : Module.Basis ι k V) (F : Module.End k V) :
    endToDerivationLieAlgebra b F =
      TauCeti.derivationEquivDerivationLieAlgebra (endToDerivation b F) :=
  (rfl)

/-- Evaluation of `MvPolynomial.endToDerivationLieAlgebra b F` on a polynomial. -/
@[simp, grind =]
theorem endToDerivationLieAlgebra_apply (b : Module.Basis ι k V) (F : Module.End k V)
    (p : MvPolynomial ι k) :
    (endToDerivationLieAlgebra b F : Module.End k (MvPolynomial ι k)) p =
      endToDerivation b F p := by
  rw [endToDerivationLieAlgebra_def, TauCeti.derivationEquivDerivationLieAlgebra_apply]

/-- `MvPolynomial.endToDerivationLieAlgebra b` is injective. -/
theorem endToDerivationLieAlgebra_injective (b : Module.Basis ι k V) :
    Function.Injective (endToDerivationLieAlgebra b) :=
  TauCeti.derivationEquivDerivationLieAlgebra.injective.comp (endToDerivation_injective b)

private theorem prefixWord_map {α β : Type*} (f : α → β) (D : ℕ → α) (n : ℕ) :
    (Module.End.prefixWord D n).map f = Module.End.prefixWord (fun i ↦ f (D i)) n := by
  induction n with
  | zero => simp [Module.End.prefixWord_zero]
  | succ m ihm =>
    rw [Module.End.prefixWord_succ, List.map_cons, ihm, Module.End.prefixWord_succ]

private theorem exists_list_map_eq_of_forall_mem_image {α β : Type*} (f : α → β)
    (s : Set α) {l : List β} (hl : ∀ b ∈ l, b ∈ f '' s) :
    ∃ a : List α, (∀ x ∈ a, x ∈ s) ∧ a.map f = l := by
  induction l with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons b l ih =>
    obtain ⟨x, hx, rfl⟩ := hl b (by simp)
    obtain ⟨a, ha, ha_eq⟩ := ih fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)
    refine ⟨x :: a, fun y hy ↦ ?_, by simp [ha_eq]⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx
    · exact ha y hy'

private theorem word_prod_endToDerivationLieAlgebra_basisLinearLift (b : Module.Basis ι k V)
    (w : List (Module.End k V)) (v : V) :
    (w.map fun F ↦ (endToDerivationLieAlgebra b F : Module.End k (MvPolynomial ι k))).prod
        (basisLinearLift b v) =
      basisLinearLift b (w.prod v) := by
  induction w with
  | nil => simp
  | cons F w ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, mul_apply_eq_comp, mul_apply_eq_comp,
      ih, endToDerivationLieAlgebra_apply, endToDerivation_apply_basisLinearLift]

/-- Daigle's lift preserves and reflects local nilpotency for arbitrary sets
$\Delta \subseteq \mathrm{End}_k(V)$. -/
theorem isLocallyNilpotentSet_endToDerivationLieAlgebra_iff (b : Module.Basis ι k V)
    (Δ : Set (Module.End k V)) :
    Module.End.IsLocallyNilpotentSet Δ ↔
      Module.End.IsLocallyNilpotentSet (Subtype.val '' (endToDerivationLieAlgebra b '' Δ)) := by
  constructor
  · intro hΔ
    rw [TauCeti.derivationLieAlgebra.isLocallyNilpotentSet_iff_of_adjoin_eq_top
      (endToDerivationLieAlgebra b '' Δ) (adjoin_range_basisLinearLift b)]
    rintro _ ⟨v, rfl⟩
    rw [TauCeti.derivationLieAlgebra.mem_locallyNilpotentSubalgebra_iff]
    intro D hD
    choose D' hD'mem hD'val using hD
    choose F hFΔ hFval using hD'mem
    rw [Module.End.isLocallyNilpotentSet_iff] at hΔ
    obtain ⟨n, hn, h0⟩ := hΔ v F hFΔ
    refine ⟨n, hn, ?_⟩
    have hpref : Module.End.prefixWord D n =
        (Module.End.prefixWord F n).map
          (fun H ↦ (endToDerivationLieAlgebra b H : Module.End k (MvPolynomial ι k))) := by
      rw [prefixWord_map]
      congr 1
      exact funext fun i ↦ by rw [← hD'val i, ← hFval i]
    rw [hpref, word_prod_endToDerivationLieAlgebra_basisLinearLift, h0, map_zero]
  · rw [Module.End.isLocallyNilpotentSet_iff, Module.End.isLocallyNilpotentSet_iff]
    intro hψ v F hF
    let D : ℕ → Module.End k (MvPolynomial ι k) :=
      fun i ↦ (endToDerivationLieAlgebra b (F i) : Module.End k (MvPolynomial ι k))
    have hD : ∀ i, D i ∈ Subtype.val '' (endToDerivationLieAlgebra b '' Δ) :=
      fun i ↦ ⟨endToDerivationLieAlgebra b (F i), ⟨F i, hF i, rfl⟩, rfl⟩
    obtain ⟨n, hn, h0⟩ := hψ (basisLinearLift b v) D hD
    refine ⟨n, hn, ?_⟩
    rw [← prefixWord_map (fun H ↦ (endToDerivationLieAlgebra b H :
      Module.End k (MvPolynomial ι k))), word_prod_endToDerivationLieAlgebra_basisLinearLift] at h0
    exact basisLinearLift_injective b (by simpa using h0)

/-- Daigle's lift preserves and reflects uniform local nilpotency for arbitrary sets
$\Delta \subseteq \mathrm{End}_k(V)$. -/
theorem isUniformlyLocallyNilpotentSet_endToDerivationLieAlgebra_iff (b : Module.Basis ι k V)
    (Δ : Set (Module.End k V)) :
    Module.End.IsUniformlyLocallyNilpotentSet Δ ↔
      Module.End.IsUniformlyLocallyNilpotentSet
        (Subtype.val '' (endToDerivationLieAlgebra b '' Δ)) := by
  constructor
  · intro hΔ
    rw [TauCeti.derivationLieAlgebra.isUniformlyLocallyNilpotentSet_iff_of_adjoin_eq_top
      (endToDerivationLieAlgebra b '' Δ) (adjoin_range_basisLinearLift b)]
    rintro _ ⟨v, rfl⟩
    rw [TauCeti.derivationLieAlgebra.mem_uniformlyLocallyNilpotentSubalgebra_iff]
    rw [Module.End.isUniformlyLocallyNilpotentSet_iff] at hΔ
    obtain ⟨n, hn, hv⟩ := hΔ v
    refine ⟨n, hn, fun w hw hlen ↦ ?_⟩
    have hw' : ∀ G ∈ w, G ∈ (fun F ↦
        (endToDerivationLieAlgebra b F : Module.End k (MvPolynomial ι k))) '' Δ := by
      intro G hG
      obtain ⟨_, ⟨F, hFΔ, rfl⟩, rfl⟩ := hw G hG
      exact ⟨F, hFΔ, rfl⟩
    obtain ⟨wV, hwVΔ, rfl⟩ := exists_list_map_eq_of_forall_mem_image _ Δ hw'
    rw [List.length_map] at hlen
    rw [word_prod_endToDerivationLieAlgebra_basisLinearLift, hv wV hwVΔ hlen, map_zero]
  · rw [Module.End.isUniformlyLocallyNilpotentSet_iff,
      Module.End.isUniformlyLocallyNilpotentSet_iff]
    intro hψ v
    obtain ⟨n, hn, hw⟩ := hψ (basisLinearLift b v)
    refine ⟨n, hn, fun wV hwVΔ hlen ↦ ?_⟩
    have h0 := hw
      (wV.map fun F ↦ (endToDerivationLieAlgebra b F : Module.End k (MvPolynomial ι k)))
      (fun G hG ↦ by
        obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hG
        exact ⟨endToDerivationLieAlgebra b F, ⟨F, hwVΔ F hF, rfl⟩, rfl⟩)
      (by simpa using hlen)
    rw [word_prod_endToDerivationLieAlgebra_basisLinearLift] at h0
    exact basisLinearLift_injective b (by simpa using h0)

end DerivationLift

section NoetherianLift

variable {k V ι : Type*} [CommRing k] [IsNoetherianRing k] [AddCommGroup V] [Module k V]

/-- Daigle's lift preserves and reflects local finiteness for arbitrary sets
$\Delta \subseteq \mathrm{End}_k(V)$ over any Noetherian commutative ring $k$. -/
theorem isLocallyFiniteSet_endToDerivationLieAlgebra_iff (b : Module.Basis ι k V)
    (Δ : Set (Module.End k V)) :
    Module.End.IsLocallyFiniteSet Δ ↔
      Module.End.IsLocallyFiniteSet (Subtype.val '' (endToDerivationLieAlgebra b '' Δ)) := by
  constructor
  · intro hΔ
    rw [TauCeti.derivationLieAlgebra.isLocallyFiniteSet_iff_of_adjoin_eq_top
      (endToDerivationLieAlgebra b '' Δ) (adjoin_range_basisLinearLift b)]
    rintro _ ⟨v, rfl⟩
    rw [TauCeti.derivationLieAlgebra.mem_locfinSubalgebra_iff, Module.End.mem_locfinSubmodule_iff]
    rw [Module.End.isLocallyFiniteSet_iff] at hΔ
    obtain ⟨U, hUFG, hvU, hUinv⟩ := hΔ v
    refine ⟨U.map (basisLinearLift b), hUFG.map _, ⟨v, hvU, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨F, hFΔ, rfl⟩, rfl⟩ _ ⟨u, huU, rfl⟩
    refine ⟨F u, hUinv F hFΔ u huU, ?_⟩
    rw [endToDerivationLieAlgebra_apply, endToDerivation_apply_basisLinearLift]
  · rw [Module.End.isLocallyFiniteSet_iff, Module.End.isLocallyFiniteSet_iff]
    intro hψ v
    obtain ⟨W, hWFG, hvW, hWinv⟩ := hψ (basisLinearLift b v)
    let U : Submodule k V := W.comap (basisLinearLift b)
    have hUle : U ≤ W.map (linearPartRetract b) := by
      intro u hu
      exact ⟨basisLinearLift b u, hu, linearPartRetract_basisLinearLift b u⟩
    have hWmapFG : (W.map (linearPartRetract b)).FG := hWFG.map _
    have hUFG : U.FG := by
      have hfin : Module.Finite k (W.map (linearPartRetract b)) :=
        Module.Finite.iff_fg.mpr hWmapFG
      have hsub : (U.comap (W.map (linearPartRetract b)).subtype).FG :=
        IsNoetherian.noetherian _
      have hmap : (U.comap (W.map (linearPartRetract b)).subtype).map
          (W.map (linearPartRetract b)).subtype = U := by
        ext u
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hu⟩ ↦ hu, fun hu ↦ ⟨hUle hu, hu⟩⟩
      rw [← hmap]
      exact hsub.map _
    refine ⟨U, hUFG, hvW, fun F hFΔ u huU ↦ ?_⟩
    change basisLinearLift b (F u) ∈ W
    rw [← endToDerivation_apply_basisLinearLift b F u, ← endToDerivationLieAlgebra_apply b F]
    exact hWinv _ ⟨endToDerivationLieAlgebra b F, ⟨F, hFΔ, rfl⟩, rfl⟩ _ huU

/-- Daigle's lift preserves and reflects weak local finiteness for arbitrary sets
$\Delta \subseteq \mathrm{End}_k(V)$ over any Noetherian commutative ring $k$. -/
theorem isWeaklyLocallyFiniteSet_endToDerivationLieAlgebra_iff (b : Module.Basis ι k V)
    (Δ : Set (Module.End k V)) :
    Module.End.IsWeaklyLocallyFiniteSet Δ ↔
      Module.End.IsWeaklyLocallyFiniteSet
        (Subtype.val '' (endToDerivationLieAlgebra b '' Δ)) := by
  let ψ : Module.End k V → Module.End k (MvPolynomial ι k) :=
    fun F ↦ (endToDerivationLieAlgebra b F : Module.End k (MvPolynomial ι k))
  have himg : Subtype.val '' (endToDerivationLieAlgebra b '' Δ) = ψ '' Δ := by
    ext G
    simp [ψ]
  have hψ_inj : Function.Injective ψ := fun F G hFG ↦
    endToDerivationLieAlgebra_injective b (Subtype.ext hFG)
  rw [himg, Module.End.isWeaklyLocallyFiniteSet_def, Module.End.isWeaklyLocallyFiniteSet_def]
  constructor
  · intro hΔ S hSfin hSsub
    let S₀ : Set (Module.End k V) := ψ ⁻¹' S
    have hS₀fin : S₀.Finite := hSfin.preimage hψ_inj.injOn
    have hS₀sub : S₀ ⊆ Δ := by
      intro F hF
      obtain ⟨G, hGΔ, hGF⟩ := hSsub hF
      rwa [← hψ_inj hGF]
    have himgS : Subtype.val '' (endToDerivationLieAlgebra b '' S₀) = S := by
      ext G
      simp only [Set.mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨F, hF, rfl⟩; exact hF
      · intro hGS
        obtain ⟨F, _, rfl⟩ := hSsub hGS
        exact ⟨F, hGS, rfl⟩
    rw [← himgS]
    exact (isLocallyFiniteSet_endToDerivationLieAlgebra_iff b S₀).mp (hΔ S₀ hS₀fin hS₀sub)
  · intro hψ S hSfin hSsub
    have hloc : Module.End.IsLocallyFiniteSet
        (Subtype.val '' (endToDerivationLieAlgebra b '' S)) := by
      have himgS : Subtype.val '' (endToDerivationLieAlgebra b '' S) = ψ '' S := by
        ext G; simp [ψ]
      rw [himgS]
      exact hψ (ψ '' S) (hSfin.image ψ) (Set.image_mono hSsub)
    exact (isLocallyFiniteSet_endToDerivationLieAlgebra_iff b S).mpr hloc

end NoetherianLift

end DaigleLift

/-! ### 2. Coordinate-free Daigle existence theorems -/

section CoordinateFree

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem list_prod_conj_apply {R V W : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (e : V ≃ₗ[R] W) (w : List (Module.End R V)) (v : V) :
    (w.map fun F ↦ e.conj F).prod (e v) = e (w.prod v) := by
  induction w with
  | nil => simp
  | cons F w ih =>
    rw [List.map_cons, List.prod_cons, List.prod_cons, mul_apply_eq_comp, mul_apply_eq_comp,
      ih, LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

private theorem isLocallyNilpotentSet_conj_iff {R V W : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (e : V ≃ₗ[R] W) (Δ : Set (Module.End R V)) :
    Module.End.IsLocallyNilpotentSet (e.conj '' Δ) ↔ Module.End.IsLocallyNilpotentSet Δ := by
  rw [Module.End.isLocallyNilpotentSet_iff, Module.End.isLocallyNilpotentSet_iff]
  constructor
  · intro h v D hD
    obtain ⟨n, hn, h0⟩ := h (e v) (fun i ↦ e.conj (D i)) (fun i ↦ ⟨D i, hD i, rfl⟩)
    rw [← prefixWord_map (fun F ↦ e.conj F), list_prod_conj_apply] at h0
    exact ⟨n, hn, e.injective (by simpa using h0)⟩
  · intro h w D hD
    choose F hFΔ hFval using hD
    obtain ⟨n, hn, h0⟩ := h (e.symm w) F hFΔ
    have hpref : Module.End.prefixWord D n =
        (Module.End.prefixWord F n).map (fun G ↦ e.conj G) := by
      rw [prefixWord_map]; congr 1; exact funext fun i ↦ (hFval i).symm
    refine ⟨n, hn, ?_⟩
    rw [hpref, ← e.apply_symm_apply w, list_prod_conj_apply, h0, map_zero]

private theorem isUniformlyLocallyNilpotentSet_conj_iff {R V W : Type*} [CommSemiring R]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
    (e : V ≃ₗ[R] W) (Δ : Set (Module.End R V)) :
    Module.End.IsUniformlyLocallyNilpotentSet (e.conj '' Δ) ↔
      Module.End.IsUniformlyLocallyNilpotentSet Δ := by
  rw [Module.End.isUniformlyLocallyNilpotentSet_iff,
    Module.End.isUniformlyLocallyNilpotentSet_iff]
  constructor
  · intro h v
    obtain ⟨n, hn, hw⟩ := h (e v)
    refine ⟨n, hn, fun wV hwV hlen ↦ ?_⟩
    have h0 := hw (wV.map fun F ↦ e.conj F) (fun G hG ↦ by
        obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hG; exact ⟨F, hwV F hF, rfl⟩)
      (by simpa using hlen)
    rw [list_prod_conj_apply] at h0
    exact e.injective (by simpa using h0)
  · intro h w
    obtain ⟨n, hn, hwV⟩ := h (e.symm w)
    refine ⟨n, hn, fun wW hwW hlen ↦ ?_⟩
    obtain ⟨wV, hwVΔ, rfl⟩ := exists_list_map_eq_of_forall_mem_image e.conj Δ hwW
    rw [List.length_map] at hlen
    rw [← e.apply_symm_apply w, list_prod_conj_apply, hwV wV hwVΔ hlen, map_zero]

/-- Coordinate-free Daigle polynomial derivation lift for any index type $\iota$ of cardinality
equal to $\mathrm{rank}_k(V)$. -/
theorem exists_endToDerivationLieAlgebra_of_card_eq_rank.{u, v, w}
    {k : Type u} {V : Type v} {ι : Type w} [Field k] [AddCommGroup V] [Module k V]
    (hcard : Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{w} (Module.rank k V)) :
    ∃ (ν : V →ₗ[k] MvPolynomial ι k)
      (ψ : Module.End k V →ₗ⁅k⁆ TauCeti.derivationLieAlgebra k (MvPolynomial ι k)),
      Function.Injective ν ∧ Function.Injective ψ ∧
      Algebra.adjoin k (Set.range ν) = ⊤ ∧
      (∀ (F : Module.End k V) (v : V),
        (ψ F : Module.End k (MvPolynomial ι k)) (ν v) = ν (F v)) ∧
      (∀ Δ : Set (Module.End k V),
        (Module.End.IsLocallyNilpotentSet Δ ↔
          Module.End.IsLocallyNilpotentSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsUniformlyLocallyNilpotentSet Δ ↔
          Module.End.IsUniformlyLocallyNilpotentSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsLocallyFiniteSet Δ ↔
          Module.End.IsLocallyFiniteSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsWeaklyLocallyFiniteSet Δ ↔
          Module.End.IsWeaklyLocallyFiniteSet (Subtype.val '' (ψ '' Δ)))) := by
  let b₀ := Module.Basis.ofVectorSpace k V
  have hmk : Cardinal.lift.{v} (Cardinal.mk ι) =
      Cardinal.lift.{w} (Cardinal.mk (Module.Basis.ofVectorSpaceIndex k V)) := by
    rw [hcard, b₀.mk_eq_rank'']
  obtain ⟨e₀⟩ := Cardinal.lift_mk_eq'.mp hmk
  let b : Module.Basis ι k V := b₀.reindex e₀.symm
  refine ⟨basisLinearLift b, endToDerivationLieAlgebra b,
    basisLinearLift_injective b, endToDerivationLieAlgebra_injective b,
    adjoin_range_basisLinearLift b, fun F v ↦ ?_, fun Δ ↦ ?_⟩
  · rw [endToDerivationLieAlgebra_apply, endToDerivation_apply_basisLinearLift]
  · exact ⟨isLocallyNilpotentSet_endToDerivationLieAlgebra_iff b Δ,
      isUniformlyLocallyNilpotentSet_endToDerivationLieAlgebra_iff b Δ,
      isLocallyFiniteSet_endToDerivationLieAlgebra_iff b Δ,
      isWeaklyLocallyFiniteSet_endToDerivationLieAlgebra_iff b Δ⟩

/-- Coordinate-free Daigle polynomial derivation lift for $k[X_i : i \in \iota]$ whenever its
transcendence degree over $k$ equals $\mathrm{rank}_k(V)$. -/
theorem exists_endToDerivationLieAlgebra_of_trdeg_eq_rank.{u, v, w}
    {k : Type u} {V : Type v} {ι : Type w} [Field k] [AddCommGroup V] [Module k V]
    (htrdeg : Cardinal.lift.{v} (Algebra.trdeg k (MvPolynomial ι k)) =
      Cardinal.lift.{max u w} (Module.rank k V)) :
    ∃ (ν : V →ₗ[k] MvPolynomial ι k)
      (ψ : Module.End k V →ₗ⁅k⁆ TauCeti.derivationLieAlgebra k (MvPolynomial ι k)),
      Function.Injective ν ∧ Function.Injective ψ ∧
      Algebra.adjoin k (Set.range ν) = ⊤ ∧
      (∀ (F : Module.End k V) (v : V),
        (ψ F : Module.End k (MvPolynomial ι k)) (ν v) = ν (F v)) ∧
      (∀ Δ : Set (Module.End k V),
        (Module.End.IsLocallyNilpotentSet Δ ↔
          Module.End.IsLocallyNilpotentSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsUniformlyLocallyNilpotentSet Δ ↔
          Module.End.IsUniformlyLocallyNilpotentSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsLocallyFiniteSet Δ ↔
          Module.End.IsLocallyFiniteSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsWeaklyLocallyFiniteSet Δ ↔
          Module.End.IsWeaklyLocallyFiniteSet (Subtype.val '' (ψ '' Δ)))) := by
  have hcard : Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{w} (Module.rank k V) := by
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_lift] at htrdeg
    have hlift : Cardinal.lift.{u} (Cardinal.lift.{v} (Cardinal.mk ι)) =
        Cardinal.lift.{u} (Cardinal.lift.{w} (Module.rank k V)) := by
      simpa [Cardinal.lift_lift] using htrdeg
    exact Cardinal.lift_inj.mp hlift
  exact exists_endToDerivationLieAlgebra_of_card_eq_rank hcard

/-- Same-universe specialization of `MvPolynomial.exists_endToDerivationLieAlgebra_of_trdeg_eq_rank`
without `Cardinal.lift`. -/
theorem exists_endToDerivationLieAlgebra_of_trdeg_eq_rank'.{u}
    {k V ι : Type u} [Field k] [AddCommGroup V] [Module k V]
    (htrdeg : Algebra.trdeg k (MvPolynomial ι k) = Module.rank k V) :
    ∃ (ν : V →ₗ[k] MvPolynomial ι k)
      (ψ : Module.End k V →ₗ⁅k⁆ TauCeti.derivationLieAlgebra k (MvPolynomial ι k)),
      Function.Injective ν ∧ Function.Injective ψ ∧
      Algebra.adjoin k (Set.range ν) = ⊤ ∧
      (∀ (F : Module.End k V) (v : V),
        (ψ F : Module.End k (MvPolynomial ι k)) (ν v) = ν (F v)) ∧
      (∀ Δ : Set (Module.End k V),
        (Module.End.IsLocallyNilpotentSet Δ ↔
          Module.End.IsLocallyNilpotentSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsUniformlyLocallyNilpotentSet Δ ↔
          Module.End.IsUniformlyLocallyNilpotentSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsLocallyFiniteSet Δ ↔
          Module.End.IsLocallyFiniteSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsWeaklyLocallyFiniteSet Δ ↔
          Module.End.IsWeaklyLocallyFiniteSet (Subtype.val '' (ψ '' Δ)))) :=
  exists_endToDerivationLieAlgebra_of_trdeg_eq_rank (by simpa using htrdeg)

/-- Coordinate-free Daigle polynomial derivation lift for any commutative $k$-algebra $B$
isomorphic to a polynomial algebra $k[X_i : i \in \iota]$ with
$\mathrm{trdeg}_k(B) = \mathrm{rank}_k(V)$. -/
theorem exists_endToDerivationLieAlgebra_of_algEquiv.{u, v, w, uB}
    {k : Type u} {V : Type v} {ι : Type w} {B : Type uB}
    [Field k] [AddCommGroup V] [Module k V] [CommRing B] [Algebra k B]
    (e : MvPolynomial ι k ≃ₐ[k] B)
    (htrdeg : Cardinal.lift.{v} (Algebra.trdeg k B) =
      Cardinal.lift.{uB} (Module.rank k V)) :
    ∃ (ν : V →ₗ[k] B)
      (ψ : Module.End k V →ₗ⁅k⁆ TauCeti.derivationLieAlgebra k B),
      Function.Injective ν ∧ Function.Injective ψ ∧
      Algebra.adjoin k (Set.range ν) = ⊤ ∧
      (∀ (F : Module.End k V) (v : V), (ψ F : Module.End k B) (ν v) = ν (F v)) ∧
      (∀ Δ : Set (Module.End k V),
        (Module.End.IsLocallyNilpotentSet Δ ↔
          Module.End.IsLocallyNilpotentSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsUniformlyLocallyNilpotentSet Δ ↔
          Module.End.IsUniformlyLocallyNilpotentSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsLocallyFiniteSet Δ ↔
          Module.End.IsLocallyFiniteSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsWeaklyLocallyFiniteSet Δ ↔
          Module.End.IsWeaklyLocallyFiniteSet (Subtype.val '' (ψ '' Δ)))) := by
  have hcard : Cardinal.lift.{v} (Cardinal.mk ι) = Cardinal.lift.{w} (Module.rank k V) := by
    have h1 := congrArg Cardinal.lift.{max u w} htrdeg
    have h2 := congrArg Cardinal.lift.{v} e.lift_trdeg_eq.symm
    rw [MvPolynomial.trdeg_of_isDomain] at h2
    have h3 : Cardinal.lift.{max u uB} (Cardinal.lift.{v} (Cardinal.mk ι)) =
        Cardinal.lift.{max u uB} (Cardinal.lift.{w} (Module.rank k V)) := by
      calc Cardinal.lift.{max u uB} (Cardinal.lift.{v} (Cardinal.mk ι))
          = Cardinal.lift.{v} (Cardinal.lift.{uB} (Cardinal.lift.{u} (Cardinal.mk ι))) := by
              simp [Cardinal.lift_lift]
        _ = Cardinal.lift.{max u w} (Cardinal.lift.{v} (Algebra.trdeg k B)) := by
              rw [← h2]; simp [Cardinal.lift_lift]
        _ = Cardinal.lift.{max u w} (Cardinal.lift.{uB} (Module.rank k V)) := h1
        _ = Cardinal.lift.{max u uB} (Cardinal.lift.{w} (Module.rank k V)) := by
              simp [Cardinal.lift_lift]
    exact Cardinal.lift_inj.mp h3
  obtain ⟨ν₀, ψ₀, hν₀_inj, hψ₀_inj, hν₀_adj, hcomm₀, hiff₀⟩ :=
    exists_endToDerivationLieAlgebra_of_card_eq_rank hcard
  let c : TauCeti.derivationLieAlgebra k (MvPolynomial ι k) ≃ₗ⁅k⁆
      TauCeti.derivationLieAlgebra k B :=
    TauCeti.derivationLieAlgebraCongr e.toLinearEquiv (fun x y ↦ map_mul e x y)
  have hc_apply : ∀ D x,
      (c D : Module.End k B) x = e ((D : Module.End k (MvPolynomial ι k)) (e.symm x)) :=
    TauCeti.derivationLieAlgebraCongr_apply e.toLinearEquiv (fun a b ↦ map_mul e a b)
  let ν : V →ₗ[k] B := e.toLinearEquiv.toLinearMap.comp ν₀
  let ψ : Module.End k V →ₗ⁅k⁆ TauCeti.derivationLieAlgebra k B := c.toLieHom.comp ψ₀
  refine ⟨ν, ψ, e.injective.comp hν₀_inj, c.injective.comp hψ₀_inj, ?_, fun F v ↦ ?_,
    fun Δ ↦ ?_⟩
  · have hrange : Set.range ν = e.toAlgHom '' Set.range ν₀ := by
      ext y; simp [ν, Set.mem_range]
    rw [hrange, ← AlgHom.map_adjoin, hν₀_adj, Algebra.map_top, eq_top_iff]
    exact fun b _ ↦ ⟨e.symm b, e.apply_symm_apply b⟩
  · change (c (ψ₀ F) : Module.End k B) (e (ν₀ v)) = e (ν₀ (F v))
    rw [hc_apply, e.symm_apply_apply, hcomm₀ F v]
  · have himg : Subtype.val '' (ψ '' Δ) =
        e.toLinearEquiv.conj '' (Subtype.val '' (ψ₀ '' Δ)) := by
      ext G
      simp only [Set.mem_image, exists_exists_and_eq_and]
      refine exists_congr fun F ↦ and_congr_right fun _ ↦ ?_
      have heq : (ψ F : Module.End k B) =
          e.toLinearEquiv.conj (ψ₀ F : Module.End k (MvPolynomial ι k)) :=
        LinearMap.ext fun x ↦ hc_apply (ψ₀ F) x
      rw [heq]
    rw [himg, isLocallyNilpotentSet_conj_iff, isUniformlyLocallyNilpotentSet_conj_iff,
      e.toLinearEquiv.isLocallyFiniteSet_conj_iff,
      e.toLinearEquiv.isWeaklyLocallyFiniteSet_conj_iff]
    exact hiff₀ Δ

/-- Same-universe specialization of `MvPolynomial.exists_endToDerivationLieAlgebra_of_algEquiv`
without `Cardinal.lift`. -/
theorem exists_endToDerivationLieAlgebra_of_algEquiv'.{u, w}
    {k V B : Type u} {ι : Type w} [Field k] [AddCommGroup V] [Module k V] [CommRing B] [Algebra k B]
    (e : MvPolynomial ι k ≃ₐ[k] B) (htrdeg : Algebra.trdeg k B = Module.rank k V) :
    ∃ (ν : V →ₗ[k] B)
      (ψ : Module.End k V →ₗ⁅k⁆ TauCeti.derivationLieAlgebra k B),
      Function.Injective ν ∧ Function.Injective ψ ∧
      Algebra.adjoin k (Set.range ν) = ⊤ ∧
      (∀ (F : Module.End k V) (v : V), (ψ F : Module.End k B) (ν v) = ν (F v)) ∧
      (∀ Δ : Set (Module.End k V),
        (Module.End.IsLocallyNilpotentSet Δ ↔
          Module.End.IsLocallyNilpotentSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsUniformlyLocallyNilpotentSet Δ ↔
          Module.End.IsUniformlyLocallyNilpotentSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsLocallyFiniteSet Δ ↔
          Module.End.IsLocallyFiniteSet (Subtype.val '' (ψ '' Δ))) ∧
        (Module.End.IsWeaklyLocallyFiniteSet Δ ↔
          Module.End.IsWeaklyLocallyFiniteSet (Subtype.val '' (ψ '' Δ)))) :=
  exists_endToDerivationLieAlgebra_of_algEquiv e (by simpa using htrdeg)

end CoordinateFree

/-! ### 3. Concrete positive and negative witnesses on `MvPolynomial ℕ ℚ` -/

section ConcreteWitnesses

/-- The forward shift derivation on $R[X_n : n \in \mathbb{N}]$ sending $X_n \mapsto X_{n+1}$. -/
noncomputable def natShiftDerivation (R : Type*) [CommSemiring R] :
    Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R) :=
  MvPolynomial.mkDerivation R fun n : ℕ ↦ MvPolynomial.X (n + 1)

/-- Explicit definitional unfolding of `MvPolynomial.natShiftDerivation`. -/
theorem natShiftDerivation_def (R : Type*) [CommSemiring R] :
    natShiftDerivation R = MvPolynomial.mkDerivation R fun n : ℕ ↦ MvPolynomial.X (n + 1) :=
  (rfl)

/-- Evaluation of `MvPolynomial.natShiftDerivation` on $X_n$. -/
@[simp, grind =]
theorem natShiftDerivation_X (R : Type*) [CommSemiring R] (n : ℕ) :
    natShiftDerivation R (MvPolynomial.X n) = MvPolynomial.X (n + 1) := by
  rw [natShiftDerivation_def, MvPolynomial.mkDerivation_X]

/-- The Euler derivation on $R[X_i : i \in \iota]$ sending $X_i \mapsto X_i$. -/
noncomputable def eulerDerivation (R ι : Type*) [CommSemiring R] :
    Derivation R (MvPolynomial ι R) (MvPolynomial ι R) :=
  MvPolynomial.mkDerivation R (MvPolynomial.X (R := R) (σ := ι))

/-- Explicit definitional unfolding of `MvPolynomial.eulerDerivation`. -/
theorem eulerDerivation_def (R ι : Type*) [CommSemiring R] :
    eulerDerivation R ι = MvPolynomial.mkDerivation R (MvPolynomial.X (R := R) (σ := ι)) :=
  (rfl)

/-- Evaluation of `MvPolynomial.eulerDerivation` on $X_i$. -/
@[simp, grind =]
theorem eulerDerivation_X (R ι : Type*) [CommSemiring R] (i : ι) :
    eulerDerivation R ι (MvPolynomial.X i) = MvPolynomial.X i := by
  rw [eulerDerivation_def, MvPolynomial.mkDerivation_X]

/-- `MvPolynomial.eulerDerivation` scales every monomial $a X^s$ by its total degree
$\sum_i s(i)$. -/
theorem eulerDerivation_monomial (R : Type*) {ι : Type*} [CommSemiring R]
    (s : ι →₀ ℕ) (a : R) :
    eulerDerivation R ι (MvPolynomial.monomial s a) =
      (s.sum fun _ e ↦ e) • MvPolynomial.monomial s a := by
  rw [eulerDerivation_def, MvPolynomial.mkDerivation_monomial]
  have hterm : ∀ i ∈ s.support,
      MvPolynomial.monomial (s - Finsupp.single i 1) (s i : R) • (MvPolynomial.X i :
        MvPolynomial ι R) = s i • MvPolynomial.monomial s (1 : R) := by
    intro i hi
    have hle : Finsupp.single i 1 ≤ s :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    rw [smul_eq_mul, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      tsub_add_cancel_of_le hle, mul_one, MvPolynomial.smul_monomial, nsmul_eq_mul, mul_one]
  calc a • s.sum (fun i k ↦ MvPolynomial.monomial (s - Finsupp.single i 1) (k : R) •
          (MvPolynomial.X i : MvPolynomial ι R))
      = a • ∑ i ∈ s.support, (s i • MvPolynomial.monomial s (1 : R)) := by
          rw [Finsupp.sum]; congr 1; exact Finset.sum_congr rfl hterm
    _ = a • ((∑ i ∈ s.support, s i) • MvPolynomial.monomial s (1 : R)) := by
          congr 1; rw [Finset.sum_smul]
    _ = (s.sum fun _ e ↦ e) • (a • MvPolynomial.monomial s (1 : R)) := by
          rw [smul_comm, Finsupp.sum]
    _ = (s.sum fun _ e ↦ e) • MvPolynomial.monomial s a := by
          rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- Positive witness: the set of all partial derivatives $\{\partial / \partial X_n \mid n \in
\mathbb{N}\}$ on $\mathbb{Q}[X_n : n \in \mathbb{N}]$ is uniformly locally nilpotent. -/
theorem isUniformlyLocallyNilpotentSet_pderiv_rat :
    Module.End.IsUniformlyLocallyNilpotentSet
      (Set.range fun i : ℕ ↦
        ((MvPolynomial.pderiv i : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ)) :
          Module.End ℚ (MvPolynomial ℕ ℚ))) := by
  have himg :
      (Set.range fun i : ℕ ↦
        ((MvPolynomial.pderiv i : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ)) :
          Module.End ℚ (MvPolynomial ℕ ℚ))) =
        (fun D : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ) ↦
          (D : Module.End ℚ (MvPolynomial ℕ ℚ))) '' Set.range MvPolynomial.pderiv := by
    ext F; simp
  rw [himg, Derivation.isUniformlyLocallyNilpotentSet_iff_of_adjoin_eq_top
    (Set.range MvPolynomial.pderiv) MvPolynomial.adjoin_range_X]
  rintro _ ⟨m, rfl⟩
  rw [Derivation.mem_uniformlyLocallyNilpotentSubalgebra_iff]
  refine ⟨2, by omega, fun w hw hlen ↦ ?_⟩
  rcases w with _ | ⟨F₁, _ | ⟨F₂, _ | _⟩⟩ <;> simp at hlen
  obtain ⟨D₁, ⟨i₁, rfl⟩, rfl⟩ := hw F₁ (by simp)
  obtain ⟨D₂, ⟨i₂, rfl⟩, rfl⟩ := hw F₂ (by simp)
  simp only [List.prod_cons, List.prod_nil, mul_one, mul_apply_eq_comp, Derivation.coeFn_coe]
  by_cases h2 : i₂ = m
  · subst h2; rw [MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_one]
  · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm h2), map_zero]

/-- Positive witness: the set of all partial derivatives $\{\partial / \partial X_n \mid n \in
\mathbb{N}\}$ on $\mathbb{Q}[X_n : n \in \mathbb{N}]$ is locally nilpotent. -/
theorem isLocallyNilpotentSet_pderiv_rat :
    Module.End.IsLocallyNilpotentSet
      (Set.range fun i : ℕ ↦
        ((MvPolynomial.pderiv i : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ)) :
          Module.End ℚ (MvPolynomial ℕ ℚ))) :=
  isUniformlyLocallyNilpotentSet_pderiv_rat.isLocallyNilpotentSet

/-- Positive witness: the set of all partial derivatives $\{\partial / \partial X_n \mid n \in
\mathbb{N}\}$ on $\mathbb{Q}[X_n : n \in \mathbb{N}]$ is weakly locally finite. -/
theorem isWeaklyLocallyFiniteSet_pderiv_rat :
    Module.End.IsWeaklyLocallyFiniteSet
      (Set.range fun i : ℕ ↦
        ((MvPolynomial.pderiv i : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ)) :
          Module.End ℚ (MvPolynomial ℕ ℚ))) :=
  isLocallyNilpotentSet_pderiv_rat.isWeaklyLocallyFiniteSet

private theorem iterate_natShiftDerivation_X (k : ℕ) :
    ((natShiftDerivation ℚ : Module.End ℚ (MvPolynomial ℕ ℚ)) ^ k) (MvPolynomial.X 0) =
      MvPolynomial.X k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih]; exact natShiftDerivation_X ℚ k

/-- Negative witness: the forward shift derivation $X_n \mapsto X_{n+1}$ on
$\mathbb{Q}[X_n : n \in \mathbb{N}]$ is not locally finite. -/
theorem not_isLocallyFiniteSet_shift_rat :
    ¬ Module.End.IsLocallyFinite
      (natShiftDerivation ℚ : Module.End ℚ (MvPolynomial ℕ ℚ)) := by
  rw [Module.End.isLocallyFinite_iff]
  intro hfin
  obtain ⟨U, hUFG, hx0, hUinv⟩ := hfin (MvPolynomial.X 0)
  obtain ⟨s, hs⟩ := hUFG
  let N : ℕ := s.sup (fun p ↦ p.vars.sup id) + 1
  have hpowU : ∀ k : ℕ, (MvPolynomial.X k : MvPolynomial ℕ ℚ) ∈ U := by
    intro k
    rw [← iterate_natShiftDerivation_X k]
    induction k with
    | zero => simpa using hx0
    | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hUinv _ ih
  have hle : U ≤ LinearMap.ker (MvPolynomial.lcoeff ℚ (Finsupp.single N 1)) := by
    rw [← hs, Submodule.span_le]
    intro q hq
    rw [SetLike.mem_coe, LinearMap.mem_ker, MvPolynomial.lcoeff_apply]
    refine MvPolynomial.notMem_support_iff.mp fun hmem ↦ ?_
    have hNvar : N ∈ q.vars :=
      (MvPolynomial.mem_vars_iff_mem_support N).mpr ⟨Finsupp.single N 1, hmem, by simp⟩
    have h1 : N ≤ q.vars.sup id := Finset.le_sup (f := id) hNvar
    have h2 : q.vars.sup id ≤ s.sup (fun p : MvPolynomial ℕ ℚ ↦ p.vars.sup id) :=
      Finset.le_sup (f := fun p : MvPolynomial ℕ ℚ ↦ p.vars.sup id) hq
    omega
  have hzero : MvPolynomial.lcoeff ℚ (Finsupp.single N 1) (MvPolynomial.X N) = 0 :=
    hle (hpowU N)
  simp only [MvPolynomial.lcoeff_apply, MvPolynomial.coeff_X] at hzero
  exact one_ne_zero hzero

/-- Positive witness: the Euler derivation $X_n \mapsto X_n$ on $\mathbb{Q}[X_n : n \in \mathbb{N}]$
is locally finite. -/
theorem isLocallyFinite_eulerDerivation_rat :
    Module.End.IsLocallyFinite (eulerDerivation ℚ ℕ : Module.End ℚ (MvPolynomial ℕ ℚ)) := by
  have himg : ({(eulerDerivation ℚ ℕ : Module.End ℚ (MvPolynomial ℕ ℚ))} :
        Set (Module.End ℚ (MvPolynomial ℕ ℚ))) =
      (fun D : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ) ↦
        (D : Module.End ℚ (MvPolynomial ℕ ℚ))) '' {eulerDerivation ℚ ℕ} := by simp
  rw [Module.End.isLocallyFinite_def, himg, Derivation.isLocallyFiniteSet_iff_of_adjoin_eq_top
    {eulerDerivation ℚ ℕ} MvPolynomial.adjoin_range_X]
  rintro _ ⟨m, rfl⟩
  rw [Derivation.mem_locfinSubalgebra_iff, Module.End.mem_locfinSubmodule_iff]
  refine ⟨Submodule.span ℚ {MvPolynomial.X m}, Submodule.fg_span (Set.finite_singleton _),
    Submodule.subset_span rfl, ?_⟩
  rintro _ ⟨D, hD, rfl⟩ u hu
  obtain rfl := Set.mem_singleton_iff.mp hD
  rw [Submodule.mem_span_singleton] at hu ⊢
  obtain ⟨c, rfl⟩ := hu
  exact ⟨c, by rw [map_smul, Derivation.coeFn_coe, eulerDerivation_X]⟩

/-- Separation witness: the Euler derivation $X_n \mapsto X_n$ on
$\mathbb{Q}[X_n : n \in \mathbb{N}]$ is locally finite yet $\{E\}$ is not locally nilpotent. -/
theorem not_isLocallyNilpotentSet_euler_rat :
    Module.End.IsLocallyFinite (eulerDerivation ℚ ℕ : Module.End ℚ (MvPolynomial ℕ ℚ)) ∧
      ¬ Module.End.IsLocallyNilpotentSet
        ({(eulerDerivation ℚ ℕ : Module.End ℚ (MvPolynomial ℕ ℚ))} :
          Set (Module.End ℚ (MvPolynomial ℕ ℚ))) := by
  refine ⟨isLocallyFinite_eulerDerivation_rat, fun hln ↦ ?_⟩
  rw [Module.End.isLocallyNilpotentSet_iff] at hln
  obtain ⟨n, _, h0⟩ := hln (MvPolynomial.X 0)
    (fun _ ↦ (eulerDerivation ℚ ℕ : Module.End ℚ (MvPolynomial ℕ ℚ))) (fun _ ↦ rfl)
  have hfix : ∀ m : ℕ,
      (Module.End.prefixWord
        (fun _ ↦ (eulerDerivation ℚ ℕ : Module.End ℚ (MvPolynomial ℕ ℚ))) m).prod
        (MvPolynomial.X 0) = MvPolynomial.X 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Module.End.prefixWord_succ, List.prod_cons, mul_apply_eq_comp, ih]; exact
        eulerDerivation_X ℚ ℕ 0
  rw [hfix n] at h0
  exact MvPolynomial.X_ne_zero 0 h0

end ConcreteWitnesses

end MvPolynomial
