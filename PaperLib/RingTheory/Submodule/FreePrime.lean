module

public import PaperLib.RingTheory.Nullstellensatz.Rabinowitsch
public import PaperLib.RingTheory.Submodule.Prime
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.FractionRing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Prime, Maximal, and Hyperplane Submodules of Free Modules $R^n$

This module develops the explicit theory of prime submodules, maximal submodules, and hyperplane
submodules in finitely generated free modules $\iota \to R$, over noncommutative rings where
applicable and over commutative rings and Jacobson/polynomial rings:

- **Hyperplane submodules `Submodule.rowHyperplane`**: for an ideal $\mathfrak{a} \le R$ and a
  weight vector $u : \iota \to R$, the left submodule
  $C_{\mathfrak{a}, u} = \{r : \iota \to R \mid \sum_i r_i u_i \in \mathfrak{a}\}$ over any
  semiring $R$, together with its colon ideal $(C_{\mathfrak{p}, u} : R^\iota) = \mathfrak{p}$ and
  primality when $\mathfrak{p}$ is prime and $u \notin \mathfrak{p}^\iota$.
- **Prime saturation `Submodule.primeSaturation` and classification of $\mathfrak{p}$-prime
  submodules**: for a proper prime ideal $\mathfrak{p}$ of a commutative ring $R$ with field of
  fractions $k = \mathrm{Frac}(R / \mathfrak{p})$ and canonical map
  `Submodule.piPrimeFractionMap p ι : (ι → R) →ₛₗ[primeFractionRingHom p] (ι → k)`, an explicit
  order isomorphism `Submodule.primeSubmoduleOrderIsoSubspace` between $\mathfrak{p}$-prime
  submodules of $\iota \to R$ and proper $k$-subspaces of $\iota \to k$ (`Finite ι`), the
  saturation formula `Submodule.comap_span_image_piPrimeFractionMap`, and the characterization of
  $K(N, \mathfrak{p})$ as the infimum (and, when proper, the least element) of all
  $\mathfrak{p}$-prime submodules containing $N$.
- **Maximal $\mathfrak{p}$-prime submodules, general coatoms, and Jacobson rings**: the hyperplane
  characterizations `Submodule.maximal_isPrime_colon_univ_iff_eq_rowHyperplane` and
  `Submodule.isCoatom_iff_exists_rowHyperplane` (the latter valid over arbitrary associative rings
  $R$), together with `Submodule.eq_sInf_maximal_isPrime_colon_univ` and
  `Submodule.IsPrime.eq_sInf_isCoatom_of_isJacobsonRing`.
- **Affine polynomial rings and quotients over algebraically closed fields**:
  `MvPolynomial.rowEvaluationSubmodule` and `MvPolynomial.quotientRowEvaluationSubmodule`,
  explicit evaluation descriptions of coatoms and prime-as-coatom-intersection theorems in
  $\iota \to k[X_\sigma]$ and $\iota \to (k[X_\sigma] / J)$.

## Main declarations

- `Submodule.rowHyperplane`, `Submodule.mem_rowHyperplane`, `Submodule.ideal_smul_top_eq_pi_univ`,
  `Submodule.rowHyperplane_colon_univ_eq`, `Submodule.isPrime_rowHyperplane`.
- `Submodule.primeFractionRingHom`, `Submodule.piPrimeFractionMap`, `Submodule.primeSaturation`,
  `Submodule.mem_primeSaturation`, `Submodule.comap_span_image_piPrimeFractionMap`,
  `Submodule.primeSubmoduleOrderIsoSubspace`, `Submodule.primeSaturation_eq_sInf`,
  `Submodule.isLeast_primeSaturation`.
- `Submodule.maximal_isPrime_colon_univ_iff_eq_rowHyperplane`,
  `Submodule.eq_sInf_maximal_isPrime_colon_univ`,
  `Submodule.isCoatom_iff_exists_rowHyperplane`,
  `Submodule.IsPrime.eq_sInf_isCoatom_of_isJacobsonRing`.
- `MvPolynomial.rowEvaluationSubmodule`, `MvPolynomial.isCoatom_rowEvaluationSubmodule`,
  `Submodule.isCoatom_mvPolynomial_iff_exists_rowEvaluationSubmodule`,
  `Submodule.IsPrime.eq_sInf_isCoatom_mvPolynomial`,
  `MvPolynomial.quotientEvalRingHom`, `MvPolynomial.quotientRowEvaluationSubmodule`,
  `MvPolynomial.isCoatom_quotient_iff`.
- `Submodule.exists_isPrime_fin_two_int`, `Submodule.exists_primeSaturation_eq_top_int`.

## References

* Jaka Cimprič, *Prime and semiprime submodules of $R^n$ and a related Nullstellensatz for
  $M_n(R)$*, arXiv:2102.04786 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Submodule

/-! ### Row hyperplanes and coordinate ideal powers -/

section RowHyperplaneSemiring

variable {R ι : Type*} [Semiring R] [Fintype ι]

/-- For a left ideal $\mathfrak{a} \le R$ and a weight tuple $u : \iota \to R$, the row
hyperplane submodule $\{r : \iota \to R \mid \sum_i r_i u_i \in \mathfrak{a}\}$. -/
def rowHyperplane (a : Ideal R) (u : ι → R) : Submodule R (ι → R) where
  carrier := {r : ι → R | ∑ i : ι, r i * u i ∈ a}
  zero_mem' := by simp [a.zero_mem]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib] at hx hy ⊢
    exact a.add_mem hx hy
  smul_mem' c {x} hx := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hx ⊢
    exact a.mul_mem_left c hx

/-- Definitional unfolding of `Submodule.rowHyperplane`. -/
theorem rowHyperplane_def (a : Ideal R) (u : ι → R) :
    (rowHyperplane a u : Set (ι → R)) = {r : ι → R | ∑ i : ι, r i * u i ∈ a} :=
  rfl

@[simp, grind =]
theorem mem_rowHyperplane {a : Ideal R} {u r : ι → R} :
    r ∈ rowHyperplane a u ↔ ∑ i : ι, r i * u i ∈ a :=
  Iff.rfl

@[simp]
theorem rowHyperplane_top (u : ι → R) : rowHyperplane (⊤ : Ideal R) u = ⊤ := by
  ext r; simp

@[simp]
theorem rowHyperplane_zero (a : Ideal R) : rowHyperplane a (0 : ι → R) = ⊤ := by
  ext r; simp [a.zero_mem]

/-- `Submodule.rowHyperplane` is monotone in its ideal argument. -/
theorem rowHyperplane_mono {a b : Ideal R} (hab : a ≤ b) (u : ι → R) :
    rowHyperplane a u ≤ rowHyperplane b u :=
  fun _ hr ↦ hab (mem_rowHyperplane.mp hr)

/-- `Submodule.rowHyperplane` distributes over indexed infima of ideals. -/
theorem rowHyperplane_iInf {κ : Type*} (a : κ → Ideal R) (u : ι → R) :
    rowHyperplane (⨅ k, a k) u = ⨅ k, rowHyperplane (a k) u := by
  ext r
  simp only [mem_rowHyperplane, mem_iInf]

/-- `Submodule.rowHyperplane` distributes over set-indexed infima of ideals. -/
theorem rowHyperplane_sInf (s : Set (Ideal R)) (u : ι → R) :
    rowHyperplane (sInf s) u = ⨅ a ∈ s, rowHyperplane a u := by
  ext r
  simp only [mem_rowHyperplane, mem_sInf, mem_iInf]

end RowHyperplaneSemiring

section RowHyperplaneCommSemiring

variable {R ι : Type*} [CommSemiring R]

/-- On a finite product module $\iota \to R$ over a commutative semiring, $\mathfrak{a} \cdot \top$
equals the coordinatewise power submodule `Submodule.pi Set.univ (fun _ ↦ a)`. -/
theorem ideal_smul_top_eq_pi_univ [Finite ι] (a : Ideal R) :
    a • (⊤ : Submodule R (ι → R)) = Submodule.pi Set.univ (fun _ : ι ↦ a) := by
  classical
  cases nonempty_fintype ι
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [smul_le]
    intro r hr m _ i _
    simpa only [Pi.smul_apply, smul_eq_mul, SetLike.mem_coe] using a.mul_mem_right (m i) hr
  · have hsum : x = ∑ i : ι, x i • Pi.single i (1 : R) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    refine sum_mem fun i _ ↦ ?_
    exact smul_mem_smul (hx i trivial) mem_top

section FintypeHyperplane

variable [Fintype ι]

/-- An ideal $\mathfrak{a}$ is always contained in the full-module colon ideal of
`Submodule.rowHyperplane a u`. -/
theorem le_rowHyperplane_colon_univ (a : Ideal R) (u : ι → R) :
    a ≤ (rowHyperplane a u).colon Set.univ := by
  intro r hr
  refine mem_colon_univ_iff.mpr fun x ↦ mem_rowHyperplane.mpr ?_
  have hsum : ∑ i : ι, (r • x) i * u i = r * ∑ i : ι, x i * u i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [hsum]
  exact a.mul_mem_right _ hr

/-- For a prime ideal $\mathfrak{p}$ and a tuple $u \notin \mathfrak{p}^\iota$, the colon ideal of
`Submodule.rowHyperplane p u` is $\mathfrak{p}$. -/
theorem rowHyperplane_colon_univ_eq {p : Ideal R} (hp : p.IsPrime) {u : ι → R}
    (hu : u ∉ Submodule.pi Set.univ (fun _ : ι ↦ p)) :
    (rowHyperplane p u).colon Set.univ = p := by
  classical
  refine le_antisymm (fun r hr ↦ ?_) (le_rowHyperplane_colon_univ p u)
  rw [mem_pi] at hu
  push Not at hu
  obtain ⟨i₀, _, hi₀⟩ := hu
  have hmem := mem_rowHyperplane.mp (mem_colon_univ_iff.mp hr (Pi.single i₀ (1 : R)))
  have hsing : ∑ i : ι, (Pi.single i₀ (1 : R) : ι → R) i * u i = u i₀ := by
    simp [Pi.single_apply]
  have hmul : ∑ i : ι, (r • (Pi.single i₀ (1 : R) : ι → R)) i * u i = r * u i₀ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hsing]
  rw [hmul] at hmem
  exact (hp.mem_or_mem hmem).resolve_right hi₀

/-- For a prime ideal $\mathfrak{p}$ and a tuple $u \notin \mathfrak{p}^\iota$, the hyperplane
submodule `Submodule.rowHyperplane p u` is prime. -/
theorem isPrime_rowHyperplane {p : Ideal R} (hp : p.IsPrime) {u : ι → R}
    (hu : u ∉ Submodule.pi Set.univ (fun _ : ι ↦ p)) :
    (rowHyperplane p u).IsPrime := by
  refine ⟨fun htop ↦ ?_, fun {r x} hrx ↦ ?_⟩
  · have hcol : (rowHyperplane p u).colon Set.univ = ⊤ :=
      colon_univ_eq_top_iff.mpr htop
    rw [rowHyperplane_colon_univ_eq hp hu] at hcol
    exact hp.ne_top hcol
  · have hsum : ∑ i : ι, (r • x) i * u i = r * ∑ i : ι, x i * u i := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have hmem : r * ∑ i : ι, x i * u i ∈ p := hsum ▸ mem_rowHyperplane.mp hrx
    rcases hp.mem_or_mem hmem with hr | hx
    · exact Or.inr (le_rowHyperplane_colon_univ p u hr)
    · exact Or.inl (mem_rowHyperplane.mpr hx)

end FintypeHyperplane

end RowHyperplaneCommSemiring

section RowHyperplaneCommRing

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Congruent weight tuples modulo an ideal $\mathfrak{a}$ determine the same hyperplane
submodule. -/
theorem rowHyperplane_congr {a : Ideal R} {u v : ι → R} (huv : ∀ i, u i - v i ∈ a) :
    rowHyperplane a u = rowHyperplane a v := by
  ext r
  simp only [mem_rowHyperplane]
  have hdiff : ∑ i : ι, r i * u i - ∑ i : ι, r i * v i = ∑ i : ι, r i * (u i - v i) := by
    simp_rw [← Finset.sum_sub_distrib, mul_sub]
  have hmem : ∑ i : ι, r i * (u i - v i) ∈ a :=
    a.sum_mem fun i _ ↦ a.mul_mem_left (r i) (huv i)
  rw [← hdiff] at hmem
  exact ⟨fun hu ↦ by simpa using a.sub_mem hu hmem,
    fun hv ↦ by simpa using a.add_mem hmem hv⟩

end RowHyperplaneCommRing

/-! ### Prime saturation and the $\mathfrak{p}$-prime order isomorphism -/

section PrimeSaturation

variable {R : Type*} [CommRing R]

/-- The canonical ring homomorphism $R \to \mathrm{Frac}(R / \mathfrak{p})$ attached to an ideal
$\mathfrak{p} \le R$. -/
noncomputable def primeFractionRingHom (p : Ideal R) :
    R →+* FractionRing (R ⧸ p) :=
  (algebraMap (R ⧸ p) (FractionRing (R ⧸ p))).comp (Ideal.Quotient.mk p)

/-- Definitional unfolding of `Submodule.primeFractionRingHom`. -/
theorem primeFractionRingHom_def (p : Ideal R) :
    primeFractionRingHom p =
      (algebraMap (R ⧸ p) (FractionRing (R ⧸ p))).comp (Ideal.Quotient.mk p) :=
  rfl

@[simp, grind =]
theorem primeFractionRingHom_apply (p : Ideal R) (r : R) :
    primeFractionRingHom p r =
      algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p r) :=
  rfl

/-- The kernel of `Submodule.primeFractionRingHom p` for any ideal $\mathfrak{p}$ is
$\mathfrak{p}$. -/
@[simp]
theorem ker_primeFractionRingHom (p : Ideal R) :
    RingHom.ker (primeFractionRingHom p) = p := by
  ext r
  rw [RingHom.mem_ker, primeFractionRingHom_apply, IsFractionRing.to_map_eq_zero_iff,
    Ideal.Quotient.eq_zero_iff_mem]

/-- A ring element maps to $0$ in $\mathrm{Frac}(R / \mathfrak{p})$ if and only if it belongs to
$\mathfrak{p}$. -/
@[grind =]
theorem primeFractionRingHom_eq_zero_iff (p : Ideal R) {r : R} :
    primeFractionRingHom p r = 0 ↔ r ∈ p := by
  rw [← RingHom.mem_ker, ker_primeFractionRingHom]

/-- Componentwise semilinear map $(\iota \to R) \to (\iota \to \mathrm{Frac}(R / \mathfrak{p}))$
induced by `Submodule.primeFractionRingHom p`. -/
noncomputable def piPrimeFractionMap (p : Ideal R) (ι : Type*) :
    (ι → R) →ₛₗ[primeFractionRingHom p] (ι → FractionRing (R ⧸ p)) where
  toFun r i := primeFractionRingHom p (r i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- Definitional coordinate formula for `Submodule.piPrimeFractionMap`. -/
theorem piPrimeFractionMap_def (p : Ideal R) (ι : Type*) :
    (piPrimeFractionMap p ι : (ι → R) → (ι → FractionRing (R ⧸ p))) =
      fun r i ↦ primeFractionRingHom p (r i) :=
  rfl

@[simp, grind =]
theorem piPrimeFractionMap_apply (p : Ideal R) {ι : Type*} (r : ι → R) (i : ι) :
    piPrimeFractionMap p ι r i = primeFractionRingHom p (r i) :=
  rfl

/-- The kernel of `Submodule.piPrimeFractionMap p ι` equals $\mathfrak{p}^\iota$. -/
@[simp]
theorem ker_piPrimeFractionMap_eq_pi_univ (p : Ideal R) (ι : Type*) :
    LinearMap.ker (piPrimeFractionMap p ι) = Submodule.pi Set.univ (fun _ : ι ↦ p) := by
  ext r
  simp [LinearMap.mem_ker, funext_iff, Ideal.Quotient.eq_zero_iff_mem]

/-- The $\mathfrak{p}$-saturation $K(N, \mathfrak{p})$ of a submodule $N \le (\iota \to R)$:
all elements $r : \iota \to R$ admitting $c \notin \mathfrak{p}$ such that
$c \cdot r \in N + \mathfrak{p}^\iota$. -/
def primeSaturation {ι : Type*} (N : Submodule R (ι → R)) (p : Ideal R) (hp : p.IsPrime) :
    Submodule R (ι → R) where
  carrier := {r : ι → R | ∃ c : R, c ∉ p ∧ c • r ∈ N ⊔ Submodule.pi Set.univ (fun _ : ι ↦ p)}
  zero_mem' := ⟨1, hp.one_notMem, by simp⟩
  add_mem' {x y} hx hy := by
    obtain ⟨c₁, hc₁, hx₁⟩ := hx
    obtain ⟨c₂, hc₂, hy₂⟩ := hy
    refine ⟨c₁ * c₂, hp.mul_notMem hc₁ hc₂, ?_⟩
    rw [smul_add]
    refine add_mem ?_ ?_
    · rw [mul_comm, mul_smul]
      exact smul_mem _ c₂ hx₁
    · rw [mul_smul]
      exact smul_mem _ c₁ hy₂
  smul_mem' a {x} hx := by
    obtain ⟨c, hc, hx⟩ := hx
    refine ⟨c, hc, ?_⟩
    rw [smul_comm]
    exact smul_mem _ a hx

/-- Definitional unfolding of `Submodule.primeSaturation`. -/
theorem primeSaturation_def {ι : Type*} (N : Submodule R (ι → R)) (p : Ideal R) (hp : p.IsPrime) :
    (primeSaturation N p hp : Set (ι → R)) =
      {r : ι → R | ∃ c : R, c ∉ p ∧ c • r ∈ N ⊔ Submodule.pi Set.univ (fun _ : ι ↦ p)} :=
  rfl

@[simp, grind =]
theorem mem_primeSaturation {ι : Type*} {N : Submodule R (ι → R)} {p : Ideal R} {hp : p.IsPrime}
    {r : ι → R} :
    r ∈ primeSaturation N p hp ↔
      ∃ c : R, c ∉ p ∧ c • r ∈ N ⊔ Submodule.pi Set.univ (fun _ : ι ↦ p) :=
  Iff.rfl

/-- Every submodule $N \le (\iota \to R)$ is contained in its $\mathfrak{p}$-saturation
$K(N, \mathfrak{p})$. -/
theorem le_primeSaturation {ι : Type*} (N : Submodule R (ι → R)) (p : Ideal R) (hp : p.IsPrime) :
    N ≤ primeSaturation N p hp := by
  intro r hr
  refine mem_primeSaturation.mpr ⟨1, hp.one_notMem, ?_⟩
  rw [one_smul]
  exact mem_sup_left hr

/-- `Submodule.primeSaturation` is monotone in $N$. -/
theorem primeSaturation_mono {ι : Type*} {N₁ N₂ : Submodule R (ι → R)} (h : N₁ ≤ N₂)
    (p : Ideal R) (hp : p.IsPrime) :
    primeSaturation N₁ p hp ≤ primeSaturation N₂ p hp := by
  intro r hr
  obtain ⟨c, hc, hmem⟩ := mem_primeSaturation.mp hr
  exact mem_primeSaturation.mpr ⟨c, hc, (sup_le_sup_right h _) hmem⟩

/-- The coordinate power submodule $\mathfrak{p}^\iota$ is contained in $K(N, \mathfrak{p})$. -/
theorem pi_univ_le_primeSaturation {ι : Type*} (N : Submodule R (ι → R)) (p : Ideal R)
    (hp : p.IsPrime) :
    Submodule.pi Set.univ (fun _ : ι ↦ p) ≤ primeSaturation N p hp := by
  intro r hr
  refine mem_primeSaturation.mpr ⟨1, hp.one_notMem, ?_⟩
  rw [one_smul]
  exact mem_sup_right hr

private lemma quotientFractionRing_exists_clear_denom (p : Ideal R) [p.IsPrime]
    {κ : Type*} (s : Finset κ) (α : κ → FractionRing (R ⧸ p)) :
    ∃ c : R, c ∉ p ∧ ∀ k ∈ s, ∃ a : R,
      α k * primeFractionRingHom p c = primeFractionRingHom p a := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors (R ⧸ p)) s α
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (b : R ⧸ p)
  have hcp : c ∉ p := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hc]
    exact nonZeroDivisors.ne_zero b.property
  refine ⟨c, hcp, fun k hk ↦ ?_⟩
  obtain ⟨q, hq⟩ := hb k hk
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨a, ?_⟩
  have hmul : α k * algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) b =
      algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) q := by
    rw [mul_comm, ← Algebra.smul_def, hq]
  simpa only [primeFractionRingHom_apply, hc, ha] using hmul

/-- Contracting the $\mathrm{Frac}(R/\mathfrak{p})$-linear span of $\bm{\phi}(N)$ back along
$\bm{\phi} = \mathrm{piPrimeFractionMap}\;\mathfrak{p}\;\iota$ recovers $K(N, \mathfrak{p})$ for
every submodule $N \le (\iota \to R)$. -/
theorem comap_span_image_piPrimeFractionMap {ι : Type*} (N : Submodule R (ι → R)) (p : Ideal R)
    [hp : p.IsPrime] :
    (Submodule.span (FractionRing (R ⧸ p))
      (piPrimeFractionMap p ι '' (N : Set (ι → R)))).comap (piPrimeFractionMap p ι) =
      primeSaturation N p hp := by
  classical
  let K := FractionRing (R ⧸ p)
  let Φ := piPrimeFractionMap p ι
  ext r
  constructor
  · intro hr
    rw [mem_comap, mem_span_set] at hr
    obtain ⟨f, hsupp, hsum⟩ := hr
    have hfin : ∀ y ∈ f.support, ∃ n ∈ N, Φ n = y := fun y hy ↦ by
      have hy' : y ∈ Φ '' (N : Set (ι → R)) := hsupp hy
      simpa only [Set.mem_image, SetLike.mem_coe] using hy'
    choose n hnN hnΦ using fun y : f.support ↦ hfin y.val y.property
    obtain ⟨c, hc, hclear⟩ :=
      quotientFractionRing_exists_clear_denom p f.support (fun y ↦ f y)
    choose a ha using fun y : f.support ↦ hclear y.val y.property
    let m : ι → R := ∑ y ∈ f.support.attach, a y • n y
    have hmN : m ∈ N := N.sum_mem fun y _ ↦ N.smul_mem (a y) (hnN y)
    have hΦ : Φ (c • r - m) = 0 := by
      have hscale :
          Φ (c • r) = ∑ y ∈ f.support.attach, primeFractionRingHom p (a y) • Φ (n y) := by
        rw [map_smulₛₗ, ← hsum, Finsupp.sum, Finset.smul_sum,
          ← Finset.sum_attach f.support (fun y ↦ primeFractionRingHom p c • (f y • y))]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [smul_smul, mul_comm, ha y, hnΦ y]
      rw [map_sub, hscale, map_sum]
      simp_rw [LinearMap.map_smulₛₗ Φ]
      exact sub_self _
    have hdiff : c • r - m ∈ Submodule.pi Set.univ (fun _ : ι ↦ p) := by
      rw [← ker_piPrimeFractionMap_eq_pi_univ p ι, LinearMap.mem_ker]
      exact hΦ
    have hcr : c • r ∈ N ⊔ Submodule.pi Set.univ (fun _ : ι ↦ p) := by
      have heq : c • r = m + (c • r - m) := by simp
      rw [heq]
      exact add_mem (mem_sup_left hmN) (mem_sup_right hdiff)
    exact mem_primeSaturation.mpr ⟨c, hc, hcr⟩
  · intro hr
    obtain ⟨c, hc, hmem⟩ := mem_primeSaturation.mp hr
    obtain ⟨n, hn, s, hs, hcr⟩ := mem_sup.mp hmem
    have hΦcr : Φ (c • r) = Φ n := by
      have hs0 : Φ s = 0 := by
        rw [← LinearMap.mem_ker, ker_piPrimeFractionMap_eq_pi_univ p ι]
        exact hs
      rw [← hcr, map_add, hs0, add_zero]
    have hne : primeFractionRingHom p c ≠ 0 := by
      simpa only [ne_eq, primeFractionRingHom_eq_zero_iff] using hc
    have hspan : Φ r = (primeFractionRingHom p c)⁻¹ • Φ n := by
      rw [← hΦcr, map_smulₛₗ]
      symm
      rw [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hne, one_smul]
    rw [mem_comap, hspan]
    exact Submodule.smul_mem _ _ (subset_span ⟨n, hn, rfl⟩)

section FinitePrimeCorrespondence

variable {ι : Type*} [Finite ι]

/-- If $P \le (\iota \to R)$ is a $\mathfrak{p}$-prime submodule on a finite product, then
$K(P, \mathfrak{p}) = P$. -/
theorem primeSaturation_eq_self_of_isPrime {P : Submodule R (ι → R)} (hP : P.IsPrime)
    {p : Ideal R} (hp : p.IsPrime) (hcol : P.colon Set.univ = p) :
    primeSaturation P p hp = P := by
  refine le_antisymm (fun r hr ↦ ?_) (le_primeSaturation P p hp)
  obtain ⟨c, hc, hmem⟩ := mem_primeSaturation.mp hr
  have hpi : Submodule.pi Set.univ (fun _ : ι ↦ p) ≤ P := by
    rw [← ideal_smul_top_eq_pi_univ p, ← hcol]
    rw [smul_le]
    intro a ha m _
    exact mem_colon_univ_iff.mp ha m
  have hcr : c • r ∈ P := sup_le le_rfl hpi hmem
  exact hP.mem_of_smul_mem hcr (hcol ▸ hc)

/-- Pulling back a proper subspace $W < (\iota \to \mathrm{Frac}(R / \mathfrak{p}))$ along
`Submodule.piPrimeFractionMap p ι` yields a $\mathfrak{p}$-prime submodule of $\iota \to R$. -/
theorem isPrime_comap_piPrimeFractionMap (p : Ideal R) [p.IsPrime]
    {W : Submodule (FractionRing (R ⧸ p)) (ι → FractionRing (R ⧸ p))} (hW : W ≠ ⊤) :
    (W.comap (piPrimeFractionMap p ι)).IsPrime ∧
      (W.comap (piPrimeFractionMap p ι)).colon Set.univ = p := by
  classical
  cases nonempty_fintype ι
  let Φ := piPrimeFractionMap p ι
  have hP : (W.comap Φ).IsPrime := by
    refine ⟨fun htop ↦ hW (eq_top_iff'.mpr fun y ↦ ?_), fun {r m} hrm ↦ ?_⟩
    · obtain ⟨c, hc, hclear⟩ :=
        quotientFractionRing_exists_clear_denom p Finset.univ y
      choose a ha using fun i : ι ↦ hclear i (Finset.mem_univ i)
      have ha_mem : a ∈ W.comap Φ := htop ▸ mem_top
      have hΦa : Φ a ∈ W := mem_comap.mp ha_mem
      have hy : y = (primeFractionRingHom p c)⁻¹ • Φ a := by
        ext i
        have hne : primeFractionRingHom p c ≠ 0 := by
          simpa only [ne_eq, primeFractionRingHom_eq_zero_iff] using hc
        simp only [Pi.smul_apply, smul_eq_mul, Φ, piPrimeFractionMap_apply, ← ha i]
        rw [mul_comm (y i), inv_mul_cancel_left₀ hne]
      rw [hy]
      exact W.smul_mem _ hΦa
    · rw [mem_comap, map_smulₛₗ] at hrm
      by_cases hr : primeFractionRingHom p r = 0
      · right
        rw [primeFractionRingHom_eq_zero_iff] at hr
        refine mem_colon_univ_iff.mpr fun x ↦ ?_
        rw [mem_comap, map_smulₛₗ, (primeFractionRingHom_eq_zero_iff p).mpr hr, zero_smul]
        exact W.zero_mem
      · left
        have hmem := W.smul_mem (primeFractionRingHom p r)⁻¹ hrm
        rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at hmem
  refine ⟨hP, ?_⟩
  ext r
  rw [mem_colon_univ_iff]
  constructor
  · intro hr
    by_contra hrp
    apply hW
    rw [eq_top_iff']
    intro y
    obtain ⟨c, hc, hclear⟩ :=
      quotientFractionRing_exists_clear_denom p Finset.univ y
    choose a ha using fun i : ι ↦ hclear i (Finset.mem_univ i)
    have hra : r • a ∈ W.comap Φ := hr a
    rw [mem_comap, map_smulₛₗ] at hra
    have hne : primeFractionRingHom p r ≠ 0 := by
      simpa only [ne_eq, primeFractionRingHom_eq_zero_iff] using hrp
    have hnec : primeFractionRingHom p c ≠ 0 := by
      simpa only [ne_eq, primeFractionRingHom_eq_zero_iff] using hc
    have hΦa : Φ a ∈ W := by
      simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using
        W.smul_mem (primeFractionRingHom p r)⁻¹ hra
    have hy : y = (primeFractionRingHom p c)⁻¹ • Φ a := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Φ, piPrimeFractionMap_apply, ← ha i]
      rw [mul_comm (y i), inv_mul_cancel_left₀ hnec]
    rw [hy]
    exact W.smul_mem _ hΦa
  · intro hr x
    rw [mem_comap, map_smulₛₗ, (primeFractionRingHom_eq_zero_iff p).mpr hr, zero_smul]
    exact W.zero_mem

/-- For any $\mathrm{Frac}(R/\mathfrak{p})$-subspace
$W \le (\iota \to \mathrm{Frac}(R/\mathfrak{p}))$ on a finite index type $\iota$, the span of the
image of $\bm{\phi}^{-1}(W)$ recovers $W$. -/
theorem span_image_comap_piPrimeFractionMap (p : Ideal R) [p.IsPrime]
    (W : Submodule (FractionRing (R ⧸ p)) (ι → FractionRing (R ⧸ p))) :
    Submodule.span (FractionRing (R ⧸ p))
      (piPrimeFractionMap p ι '' (W.comap (piPrimeFractionMap p ι) : Set (ι → R))) = W := by
  classical
  cases nonempty_fintype ι
  let Φ := piPrimeFractionMap p ι
  refine le_antisymm (span_le.mpr ?_) fun w hw ↦ ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact hu
  · obtain ⟨c, hc, hclear⟩ :=
      quotientFractionRing_exists_clear_denom p Finset.univ w
    choose u hu using fun i : ι ↦ hclear i (Finset.mem_univ i)
    have hΦu : Φ u = primeFractionRingHom p c • w := by
      ext i
      simp only [Φ, piPrimeFractionMap_apply, Pi.smul_apply, smul_eq_mul, ← hu i, mul_comm]
    have hu_comap : u ∈ W.comap Φ := by
      rw [mem_comap, hΦu]
      exact W.smul_mem _ hw
    have hne : primeFractionRingHom p c ≠ 0 := by
      simpa only [ne_eq, primeFractionRingHom_eq_zero_iff] using hc
    have hw_eq : w = (primeFractionRingHom p c)⁻¹ • Φ u := by
      rw [hΦu, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hw_eq]
    exact Submodule.smul_mem _ _ (subset_span ⟨u, hu_comap, rfl⟩)

end FinitePrimeCorrespondence

/-- Canonical order isomorphism between $\mathfrak{p}$-prime submodules of $\iota \to R$ and
proper $\mathrm{Frac}(R / \mathfrak{p})$-linear subspaces of
$\iota \to \mathrm{Frac}(R / \mathfrak{p})$, for a finite index type $\iota$. -/
noncomputable def primeSubmoduleOrderIsoSubspace (p : Ideal R) [hp : p.IsPrime]
    (ι : Type*) [Finite ι] :
    {P : Submodule R (ι → R) // P.IsPrime ∧ P.colon Set.univ = p} ≃o
      {W : Submodule (FractionRing (R ⧸ p)) (ι → FractionRing (R ⧸ p)) // W ≠ ⊤} where
  toFun P :=
    ⟨Submodule.span (FractionRing (R ⧸ p))
      (piPrimeFractionMap p ι '' (P.val : Set (ι → R))), by
      intro htop
      have hcomap := comap_span_image_piPrimeFractionMap P.val p
      rw [htop, comap_top,
        primeSaturation_eq_self_of_isPrime P.property.1 hp P.property.2] at hcomap
      exact P.property.1.ne_top hcomap.symm⟩
  invFun W :=
    ⟨W.val.comap (piPrimeFractionMap p ι),
      isPrime_comap_piPrimeFractionMap p W.property⟩
  left_inv P := Subtype.ext <| by
    change (Submodule.span (FractionRing (R ⧸ p))
      (piPrimeFractionMap p ι '' (P.val : Set (ι → R)))).comap (piPrimeFractionMap p ι) = P.val
    rw [comap_span_image_piPrimeFractionMap P.val p,
      primeSaturation_eq_self_of_isPrime P.property.1 hp P.property.2]
  right_inv W := Subtype.ext <|
    span_image_comap_piPrimeFractionMap p W.val
  map_rel_iff' {P Q} := by
    refine ⟨fun h ↦ ?_, fun h ↦ span_mono (Set.image_mono h)⟩
    have hcomap := comap_mono (f := piPrimeFractionMap p ι) h
    change (Submodule.span (FractionRing (R ⧸ p))
      (piPrimeFractionMap p ι '' (P.val : Set (ι → R)))).comap (piPrimeFractionMap p ι) ≤
      (Submodule.span (FractionRing (R ⧸ p))
        (piPrimeFractionMap p ι '' (Q.val : Set (ι → R)))).comap (piPrimeFractionMap p ι) at hcomap
    rwa [comap_span_image_piPrimeFractionMap P.val p,
      comap_span_image_piPrimeFractionMap Q.val p,
      primeSaturation_eq_self_of_isPrime P.property.1 hp P.property.2,
      primeSaturation_eq_self_of_isPrime Q.property.1 hp Q.property.2] at hcomap

/-- Definitional forward formula for `Submodule.primeSubmoduleOrderIsoSubspace`. -/
theorem primeSubmoduleOrderIsoSubspace_def (p : Ideal R) [p.IsPrime] (ι : Type*) [Finite ι]
    (P : {P : Submodule R (ι → R) // P.IsPrime ∧ P.colon Set.univ = p}) :
    (primeSubmoduleOrderIsoSubspace p ι P :
      Submodule (FractionRing (R ⧸ p)) (ι → FractionRing (R ⧸ p))) =
      Submodule.span (FractionRing (R ⧸ p))
        (piPrimeFractionMap p ι '' (P.val : Set (ι → R))) :=
  rfl

@[simp, grind =]
theorem primeSubmoduleOrderIsoSubspace_apply (p : Ideal R) [p.IsPrime] (ι : Type*) [Finite ι]
    (P : {P : Submodule R (ι → R) // P.IsPrime ∧ P.colon Set.univ = p}) :
    (primeSubmoduleOrderIsoSubspace p ι P :
      Submodule (FractionRing (R ⧸ p)) (ι → FractionRing (R ⧸ p))) =
      Submodule.span (FractionRing (R ⧸ p))
        (piPrimeFractionMap p ι '' (P.val : Set (ι → R))) :=
  rfl

@[simp, grind =]
theorem primeSubmoduleOrderIsoSubspace_symm_apply (p : Ideal R) [p.IsPrime] (ι : Type*)
    [Finite ι]
    (W : {W : Submodule (FractionRing (R ⧸ p)) (ι → FractionRing (R ⧸ p)) // W ≠ ⊤}) :
    ((primeSubmoduleOrderIsoSubspace p ι).symm W : Submodule R (ι → R)) =
      W.val.comap (piPrimeFractionMap p ι) :=
  rfl

section SaturationOrder

variable {ι : Type*} [Finite ι]

/-- Unconditionally over any finite product $\iota \to R$, $K(N, \mathfrak{p})$ equals the infimum
of all $\mathfrak{p}$-prime submodules containing $N$ (in particular, $K(N, \mathfrak{p}) = \top$
whenever no $\mathfrak{p}$-prime submodule contains $N$). -/
theorem primeSaturation_eq_sInf (N : Submodule R (ι → R)) (p : Ideal R) (hp : p.IsPrime) :
    primeSaturation N p hp =
      sInf {P : Submodule R (ι → R) | P.IsPrime ∧ P.colon Set.univ = p ∧ N ≤ P} := by
  classical
  have : p.IsPrime := hp
  let W := Submodule.span (FractionRing (R ⧸ p))
    (piPrimeFractionMap p ι '' (N : Set (ι → R)))
  by_cases hW : W = ⊤
  · have hsat : primeSaturation N p hp = ⊤ := by
      rw [← comap_span_image_piPrimeFractionMap N p]
      change W.comap (piPrimeFractionMap p ι) = ⊤
      rw [hW, comap_top]
    have hemp : {P : Submodule R (ι → R) | P.IsPrime ∧ P.colon Set.univ = p ∧ N ≤ P} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro P ⟨hP, hcol, hNP⟩
      have htop : primeSaturation N p hp ≤ primeSaturation P p hp := primeSaturation_mono hNP p hp
      rw [hsat, primeSaturation_eq_self_of_isPrime hP hp hcol] at htop
      exact hP.ne_top (top_unique htop)
    rw [hsat, hemp, sInf_empty]
  · obtain ⟨hPrime, hcol⟩ := isPrime_comap_piPrimeFractionMap p hW
    have hcomap : W.comap (piPrimeFractionMap p ι) = primeSaturation N p hp :=
      comap_span_image_piPrimeFractionMap N p
    refine le_antisymm (le_sInf fun P ⟨hP, hPcol, hNP⟩ ↦ ?_) (sInf_le ?_)
    · rw [← primeSaturation_eq_self_of_isPrime hP hp hPcol]
      exact primeSaturation_mono hNP p hp
    · rw [← hcomap]
      exact ⟨hPrime, hcol, hcomap ▸ le_primeSaturation N p hp⟩

/-- $K(N, \mathfrak{p}) \neq \top$ if and only if at least one $\mathfrak{p}$-prime submodule of
$\iota \to R$ contains $N$. -/
theorem primeSaturation_ne_top_iff_exists_isPrime (N : Submodule R (ι → R)) (p : Ideal R)
    (hp : p.IsPrime) :
    primeSaturation N p hp ≠ ⊤ ↔
      ∃ P : Submodule R (ι → R), P.IsPrime ∧ P.colon Set.univ = p ∧ N ≤ P := by
  classical
  have : p.IsPrime := hp
  let W := Submodule.span (FractionRing (R ⧸ p))
    (piPrimeFractionMap p ι '' (N : Set (ι → R)))
  constructor
  · intro hne
    have hW : W ≠ ⊤ := fun htop ↦ hne <| by
      rw [← comap_span_image_piPrimeFractionMap N p]
      change W.comap (piPrimeFractionMap p ι) = ⊤
      rw [htop, comap_top]
    obtain ⟨hPrime, hcol⟩ := isPrime_comap_piPrimeFractionMap p hW
    rw [comap_span_image_piPrimeFractionMap N p] at hPrime hcol
    exact ⟨primeSaturation N p hp, hPrime, hcol, le_primeSaturation N p hp⟩
  · rintro ⟨P, hP, hcol, hNP⟩ htop
    have hle := primeSaturation_mono hNP p hp
    rw [htop, primeSaturation_eq_self_of_isPrime hP hp hcol] at hle
    exact hP.ne_top (top_unique hle)

/-- Whenever $K(N, \mathfrak{p}) \neq \top$, it is $\mathfrak{p}$-prime and is the least
$\mathfrak{p}$-prime submodule containing $N$. -/
theorem isLeast_primeSaturation (N : Submodule R (ι → R)) (p : Ideal R) (hp : p.IsPrime)
    (hne : primeSaturation N p hp ≠ ⊤) :
    IsLeast {P : Submodule R (ι → R) | P.IsPrime ∧ P.colon Set.univ = p ∧ N ≤ P}
      (primeSaturation N p hp) := by
  have : p.IsPrime := hp
  obtain ⟨P, hP, hcol, hNP⟩ := (primeSaturation_ne_top_iff_exists_isPrime N p hp).mp hne
  have hsub_ne : Submodule.span (FractionRing (R ⧸ p))
      (piPrimeFractionMap p ι '' (N : Set (ι → R))) ≠ ⊤ := by
    intro htop
    have hcomap := comap_span_image_piPrimeFractionMap N p
    rw [htop, comap_top] at hcomap
    exact hne hcomap.symm
  obtain ⟨hPrime, hcol'⟩ := isPrime_comap_piPrimeFractionMap p hsub_ne
  rw [comap_span_image_piPrimeFractionMap N p] at hPrime hcol'
  refine ⟨⟨hPrime, hcol', le_primeSaturation N p hp⟩, fun Q ⟨hQ, hQcol, hNQ⟩ ↦ ?_⟩
  rw [← primeSaturation_eq_self_of_isPrime hQ hp hQcol]
  exact primeSaturation_mono hNQ p hp

/-- Whenever $K(N, \mathfrak{p}) \neq \top$, $K(N, \mathfrak{p})$ is prime. -/
theorem isPrime_primeSaturation_of_ne_top {N : Submodule R (ι → R)} {p : Ideal R} (hp : p.IsPrime)
    (hne : primeSaturation N p hp ≠ ⊤) :
    (primeSaturation N p hp).IsPrime :=
  (isLeast_primeSaturation N p hp hne).1.1

/-- Whenever $K(N, \mathfrak{p}) \neq \top$, the colon ideal of $K(N, \mathfrak{p})$ is
$\mathfrak{p}$. -/
theorem primeSaturation_colon_univ_of_ne_top {N : Submodule R (ι → R)} {p : Ideal R}
    (hp : p.IsPrime) (hne : primeSaturation N p hp ≠ ⊤) :
    (primeSaturation N p hp).colon Set.univ = p :=
  (isLeast_primeSaturation N p hp hne).1.2.1

end SaturationOrder

end PrimeSaturation

/-! ### Maximal $\mathfrak{p}$-prime submodules, coatoms over general rings, and Jacobson rings -/

section MaximalAndCoatoms

section HyperplaneHelpers

private noncomputable def rowWeightFunctional {R ι : Type*} [CommRing R] [Fintype ι]
    (p : Ideal R) (u : ι → R) :
    (ι → FractionRing (R ⧸ p)) →ₗ[FractionRing (R ⧸ p)] FractionRing (R ⧸ p) where
  toFun z := ∑ i : ι, z i * primeFractionRingHom p (u i)
  map_add' x y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma rowWeightFunctional_apply {R ι : Type*} [CommRing R] [Fintype ι]
    (p : Ideal R) (u : ι → R) (z : ι → FractionRing (R ⧸ p)) :
    rowWeightFunctional p u z = ∑ i : ι, z i * primeFractionRingHom p (u i) :=
  rfl

private lemma comap_ker_rowWeightFunctional {R ι : Type*} [CommRing R] [Fintype ι]
    (p : Ideal R) (u : ι → R) :
    (LinearMap.ker (rowWeightFunctional p u)).comap (piPrimeFractionMap p ι) =
      rowHyperplane p u := by
  ext r
  rw [mem_comap, LinearMap.mem_ker, rowWeightFunctional_apply, mem_rowHyperplane]
  have hsum : ∑ i : ι, piPrimeFractionMap p ι r i * primeFractionRingHom p (u i) =
      primeFractionRingHom p (∑ i : ι, r i * u i) := by
    simp [map_sum, map_mul]
  rw [hsum, primeFractionRingHom_eq_zero_iff]

private lemma exists_rowHyperplane_separating {R ι : Type*} [CommRing R] [Fintype ι]
    (p : Ideal R) [p.IsPrime] (P : Submodule R (ι → R)) {x : ι → R}
    (hxW : piPrimeFractionMap p ι x ∉
      Submodule.span (FractionRing (R ⧸ p)) (piPrimeFractionMap p ι '' (P : Set (ι → R)))) :
    ∃ u : ι → R, u ∉ Submodule.pi Set.univ (fun _ : ι ↦ p) ∧
      P ≤ rowHyperplane p u ∧ x ∉ rowHyperplane p u := by
  classical
  let K := FractionRing (R ⧸ p)
  let Φ := piPrimeFractionMap p ι
  let W : Submodule K (ι → K) := Submodule.span K (Φ '' (P : Set (ι → R)))
  have hmkx : W.mkQ (Φ x) ≠ 0 := fun h0 ↦ hxW ((Submodule.Quotient.mk_eq_zero W).mp h0)
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero K hmkx
  let ψ : (ι → K) →ₗ[K] K := g.comp W.mkQ
  let α : ι → K := fun i ↦ ψ (Pi.single i (1 : K))
  have hψ_apply : ∀ z : ι → K, ψ z = ∑ i : ι, z i * α i := fun z ↦ by
    have hz : z = ∑ i : ι, z i • Pi.single i (1 : K) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    simp_rw [map_sum, map_smul, smul_eq_mul]
    rfl
  obtain ⟨c, hc, hclear⟩ := quotientFractionRing_exists_clear_denom p Finset.univ α
  choose u hu using fun i : ι ↦ hclear i (Finset.mem_univ i)
  have hne_c : primeFractionRingHom p c ≠ 0 := by
    simpa only [ne_eq, primeFractionRingHom_eq_zero_iff] using hc
  have hu_notMem : u ∉ Submodule.pi Set.univ (fun _ : ι ↦ p) := by
    intro hpi
    have hα0 : α = 0 := by
      ext i
      have hi0 : primeFractionRingHom p (u i) = 0 :=
        (primeFractionRingHom_eq_zero_iff p).mpr (mem_pi.mp hpi i trivial)
      have hmul0 : α i * primeFractionRingHom p c = 0 := by rw [hu i, hi0]
      exact (mul_eq_zero.mp hmul0).resolve_right hne_c
    exact hg (by change ψ (Φ x) = 0; rw [hψ_apply (Φ x), hα0]; simp)
  have hker : LinearMap.ker (rowWeightFunctional p u) = LinearMap.ker ψ := by
    ext z
    have hscale : rowWeightFunctional p u z = ψ z * primeFractionRingHom p c := by
      rw [rowWeightFunctional_apply, hψ_apply z, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hu i, mul_assoc]
    simp only [LinearMap.mem_ker, hscale, mul_eq_zero, hne_c, or_false]
  have hP_le : P ≤ rowHyperplane p u := fun y hy ↦ by
    have hyW : Φ y ∈ W := subset_span ⟨y, hy, rfl⟩
    have hy_ker : Φ y ∈ LinearMap.ker ψ := by
      rw [LinearMap.mem_ker]
      simp [ψ, (Submodule.Quotient.mk_eq_zero W).mpr hyW]
    rw [← hker, LinearMap.mem_ker] at hy_ker
    have hy_com : y ∈ (LinearMap.ker (rowWeightFunctional p u)).comap Φ := hy_ker
    rwa [comap_ker_rowWeightFunctional p u] at hy_com
  have hx_notMem : x ∉ rowHyperplane p u := by
    intro hx_mem
    rw [← comap_ker_rowWeightFunctional p u, mem_comap, hker, LinearMap.mem_ker] at hx_mem
    exact hg hx_mem
  exact ⟨u, hu_notMem, hP_le, hx_notMem⟩

end HyperplaneHelpers

section Cor1CommRing

variable {R ι : Type*} [CommRing R]

/-- A submodule of $\iota \to R$ is maximal among $\mathfrak{p}$-prime submodules if and only if
it equals $C_{\mathfrak{p}, u} = \mathrm{rowHyperplane}\;\mathfrak{p}\;u$ for some
$u \notin \mathfrak{p}^\iota$. -/
theorem maximal_isPrime_colon_univ_iff_eq_rowHyperplane [Fintype ι] {p : Ideal R} (hp : p.IsPrime)
    {P : Submodule R (ι → R)} :
    Maximal (fun Q : Submodule R (ι → R) ↦ Q.IsPrime ∧ Q.colon Set.univ = p) P ↔
      ∃ u : ι → R, u ∉ Submodule.pi Set.univ (fun _ : ι ↦ p) ∧ P = rowHyperplane p u := by
  classical
  have : p.IsPrime := hp
  let K := FractionRing (R ⧸ p)
  let Φ := piPrimeFractionMap p ι
  constructor
  · rintro ⟨⟨hP, hPcol⟩, hmax⟩
    let W : Submodule K (ι → K) := Submodule.span K (Φ '' (P : Set (ι → R)))
    have hW_ne : W ≠ ⊤ := by
      intro htop
      have hc := comap_span_image_piPrimeFractionMap P p
      change W.comap Φ = primeSaturation P p hp at hc
      rw [htop, comap_top, primeSaturation_eq_self_of_isPrime hP hp hPcol] at hc
      exact hP.ne_top hc.symm
    obtain ⟨y, hy⟩ := SetLike.exists_notMem_of_ne_top W hW_ne
    obtain ⟨c, hc, hclear⟩ := quotientFractionRing_exists_clear_denom p Finset.univ y
    choose a ha using fun i : ι ↦ hclear i (Finset.mem_univ i)
    have hne_c : primeFractionRingHom p c ≠ 0 := by
      simpa only [ne_eq, primeFractionRingHom_eq_zero_iff] using hc
    have haW : Φ a ∉ W := fun hmem ↦ hy <| by
      have hy_eq : y = (primeFractionRingHom p c)⁻¹ • Φ a := by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, Φ, piPrimeFractionMap_apply, ← ha i]
        rw [mul_comm (y i), inv_mul_cancel_left₀ hne_c]
      rw [hy_eq]
      exact W.smul_mem _ hmem
    obtain ⟨u, hu_notMem, hP_le, _⟩ := exists_rowHyperplane_separating p P haW
    refine ⟨u, hu_notMem, le_antisymm hP_le ?_⟩
    exact hmax ⟨isPrime_rowHyperplane hp hu_notMem, rowHyperplane_colon_univ_eq hp hu_notMem⟩ hP_le
  · rintro ⟨u, hu, rfl⟩
    refine ⟨⟨isPrime_rowHyperplane hp hu, rowHyperplane_colon_univ_eq hp hu⟩,
      fun Q ⟨hQ, hQcol⟩ hle ↦ ?_⟩
    have hu_not0 : ∃ i₀ : ι, primeFractionRingHom p (u i₀) ≠ 0 := by
      rw [mem_pi] at hu
      push Not at hu
      obtain ⟨i₀, _, hi₀⟩ := hu
      exact ⟨i₀, by simpa only [ne_eq, primeFractionRingHom_eq_zero_iff] using hi₀⟩
    obtain ⟨i₀, hi₀⟩ := hu_not0
    let ψ := rowWeightFunctional p u
    have hψ_surj : Function.Surjective ψ := fun a ↦ by
      refine ⟨(a * (primeFractionRingHom p (u i₀))⁻¹) • Pi.single i₀ (1 : K), ?_⟩
      have hsing : ((a * (primeFractionRingHom p (u i₀))⁻¹) • Pi.single i₀ (1 : K)) =
          Pi.single i₀ (a * (primeFractionRingHom p (u i₀))⁻¹) := by
        ext j; simp [Pi.single_apply]
      rw [hsing, rowWeightFunctional_apply]
      simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
    have hker_coatom : IsCoatom (LinearMap.ker ψ) := by
      rw [← isSimpleModule_iff_isCoatom]
      exact IsSimpleModule.congr (ψ.quotKerEquivOfSurjective hψ_surj)
    have hker_eq : (LinearMap.ker ψ).comap Φ = rowHyperplane p u :=
      comap_ker_rowWeightFunctional p u
    have hspan_row :
        Submodule.span K (Φ '' (rowHyperplane p u : Set (ι → R))) = LinearMap.ker ψ := by
      rw [← hker_eq]
      exact span_image_comap_piPrimeFractionMap p (LinearMap.ker ψ)
    let W := Submodule.span K (Φ '' (Q : Set (ι → R)))
    have hW_le : LinearMap.ker ψ ≤ W := by
      rw [← hspan_row]
      exact span_mono (Set.image_mono hle)
    have hQ_ne : W ≠ ⊤ :=
      (primeSubmoduleOrderIsoSubspace p ι ⟨Q, hQ, hQcol⟩).property
    have hW_eq_ker : W = LinearMap.ker ψ := by
      by_contra hne
      exact hQ_ne (hker_coatom.2 W (lt_of_le_of_ne hW_le (Ne.symm hne)))
    have hQ_le : Q ≤ rowHyperplane p u := by
      rw [← primeSaturation_eq_self_of_isPrime hQ hp hQcol,
        ← comap_span_image_piPrimeFractionMap Q p, ← hker_eq]
      exact comap_mono hW_eq_ker.le
    exact hQ_le

/-- Every $\mathfrak{p}$-prime submodule of $\iota \to R$ is the intersection of all maximal
$\mathfrak{p}$-prime submodules containing it. -/
theorem eq_sInf_maximal_isPrime_colon_univ [Finite ι] {p : Ideal R} (hp : p.IsPrime)
    {P : Submodule R (ι → R)} (hP : P.IsPrime) (hcol : P.colon Set.univ = p) :
    P = sInf {M : Submodule R (ι → R) |
      Maximal (fun Q : Submodule R (ι → R) ↦ Q.IsPrime ∧ Q.colon Set.univ = p) M ∧ P ≤ M} := by
  classical
  cases nonempty_fintype ι
  have : p.IsPrime := hp
  let K := FractionRing (R ⧸ p)
  let Φ := piPrimeFractionMap p ι
  refine le_antisymm (le_sInf fun M hM ↦ hM.2) fun x hx ↦ ?_
  by_contra hxP
  have hxW : Φ x ∉ Submodule.span K (Φ '' (P : Set (ι → R))) := by
    intro hmem
    have hcom : x ∈ (Submodule.span K (Φ '' (P : Set (ι → R)))).comap Φ := hmem
    rw [comap_span_image_piPrimeFractionMap P p,
      primeSaturation_eq_self_of_isPrime hP hp hcol] at hcom
    exact hxP hcom
  obtain ⟨u, hu_notMem, hP_le, hx_notMem⟩ := exists_rowHyperplane_separating p P hxW
  have hmax : Maximal (fun Q : Submodule R (ι → R) ↦ Q.IsPrime ∧ Q.colon Set.univ = p)
      (rowHyperplane p u) :=
    (maximal_isPrime_colon_univ_iff_eq_rowHyperplane hp).mpr ⟨u, hu_notMem, rfl⟩
  exact hx_notMem (Submodule.mem_sInf.mp hx _ ⟨hmax, hP_le⟩)

end Cor1CommRing

section CoatomRing

variable {R ι : Type*} [Ring R] [Fintype ι]

/-- **Stone's hyperplane characterization of maximal submodules of $R^n$**: over any associative
unital ring $R$ and any finite index type $\iota$, a submodule $M \le (\iota \to R)$ is a coatom
(maximal proper submodule) if and only if
$M = C_{\mathfrak{m}, u} = \mathrm{rowHyperplane}\;\mathfrak{m}\;u$ for some maximal left ideal
$\mathfrak{m}$ of $R$ and some $u \notin \mathfrak{m}^\iota$. -/
theorem isCoatom_iff_exists_rowHyperplane {M : Submodule R (ι → R)} :
    IsCoatom M ↔
      ∃ (m : Ideal R) (u : ι → R),
        m.IsMaximal ∧ u ∉ Submodule.pi Set.univ (fun _ : ι ↦ m) ∧ M = rowHyperplane m u := by
  classical
  constructor
  · intro hM
    have hsimple : IsSimpleModule R ((ι → R) ⧸ M) := isSimpleModule_iff_isCoatom.mpr hM
    have hex : ∃ i₀ : ι, M.mkQ (Pi.single i₀ (1 : R)) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hM_top : M = ⊤ := eq_top_iff'.mpr fun r ↦ by
        have hr : r = ∑ i : ι, r i • Pi.single i (1 : R) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [hr]
        exact M.sum_mem fun i _ ↦ M.smul_mem (r i) ((Submodule.Quotient.mk_eq_zero M).mp (hall i))
      exact hM.1 hM_top
    obtain ⟨i₀, hi₀⟩ := hex
    let e₀ := M.mkQ (Pi.single i₀ (1 : R))
    let ψ : R →ₗ[R] ((ι → R) ⧸ M) := LinearMap.toSpanSingleton R ((ι → R) ⧸ M) e₀
    have hψ_surj : Function.Surjective ψ := IsSimpleModule.toSpanSingleton_surjective R hi₀
    let m : Ideal R := LinearMap.ker ψ
    have hm : m.IsMaximal := IsSimpleModule.ker_toSpanSingleton_isMaximal R hi₀
    choose u hu using fun i : ι ↦ hψ_surj (M.mkQ (Pi.single i (1 : R)))
    refine ⟨m, u, hm, ?_, ?_⟩
    · rw [mem_pi]
      push Not
      refine ⟨i₀, trivial, ?_⟩
      change ψ (u i₀) ≠ 0
      rw [hu i₀]
      exact hi₀
    · ext r
      have hmk : M.mkQ r = ψ (∑ i : ι, r i * u i) := by
        have hr : r = ∑ i : ι, r i • Pi.single i (1 : R) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hr]
        rw [map_sum]
        have heq : ∀ i : ι, M.mkQ (r i • Pi.single i (1 : R)) = ψ (r i * u i) := fun i ↦ by
          rw [M.mkQ.map_smul, ← hu i]
          simp [ψ, mul_smul]
        simp_rw [heq]
        exact (map_sum ψ _ _).symm
      rw [← Submodule.Quotient.mk_eq_zero M]
      change M.mkQ r = 0 ↔ ∑ i : ι, r i * u i ∈ LinearMap.ker ψ
      rw [LinearMap.mem_ker, hmk]
  · rintro ⟨m, u, hm, hu, rfl⟩
    rw [mem_pi] at hu
    push Not at hu
    obtain ⟨i₀, _, hi₀⟩ := hu
    have hlt : m < m ⊔ Ideal.span {u i₀} :=
      lt_of_le_of_ne le_sup_left fun h ↦ hi₀ (h ▸ mem_sup_right (Ideal.mem_span_singleton_self _))
    have htop : m ⊔ Ideal.span {u i₀} = ⊤ := hm.out.2 _ hlt
    have h1 : (1 : R) ∈ m ⊔ Ideal.span {u i₀} := htop.symm ▸ mem_top
    obtain ⟨x, hx, z, hz, hxz⟩ := mem_sup.mp h1
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    let φ : (ι → R) →ₗ[R] (R ⧸ m) :=
      { toFun := fun r ↦ m.mkQ (∑ i : ι, r i * u i)
        map_add' := fun a b ↦ by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]
        map_smul' := fun c r ↦ by
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          exact m.mkQ.map_smul c _ }
    have hker : LinearMap.ker φ = rowHyperplane m u := by
      ext r
      change m.mkQ (∑ i : ι, r i * u i) = 0 ↔ ∑ i : ι, r i * u i ∈ m
      exact Submodule.Quotient.mk_eq_zero m
    have hφ_surj : Function.Surjective φ := fun q ↦ by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      refine ⟨(a * s) • Pi.single i₀ (1 : R), ?_⟩
      have hsing :
          ∑ i : ι, ((a * s) • (Pi.single i₀ (1 : R) : ι → R)) i * u i = a * (s * u i₀) := by
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
      have hdiff : a - a * (s * u i₀) = a * x := by
        have hs' : s * u i₀ = 1 - x := eq_sub_of_add_eq' hxz
        rw [hs', mul_sub, mul_one, sub_sub_cancel]
      change m.mkQ (∑ i : ι, ((a * s) • (Pi.single i₀ (1 : R) : ι → R)) i * u i) = m.mkQ a
      rw [hsing, eq_comm, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hdiff]
      exact m.mul_mem_left a hx
    rw [← isSimpleModule_iff_isCoatom, ← hker]
    have hsimple : IsSimpleModule R (R ⧸ m) := isSimpleModule_iff_isCoatom.mpr hm.out
    exact IsSimpleModule.congr (φ.quotKerEquivOfSurjective hφ_surj)

end CoatomRing

section JacobsonCommRing

variable {R ι : Type*} [CommRing R]

/-- Over a commutative Jacobson ring $R$ and a finite index type $\iota$, every prime submodule
of $\iota \to R$ equals the intersection of all maximal submodules (coatoms) containing it. -/
theorem IsPrime.eq_sInf_isCoatom_of_isJacobsonRing [Finite ι] [IsJacobsonRing R]
    {P : Submodule R (ι → R)} (hP : P.IsPrime) :
    P = sInf {M : Submodule R (ι → R) | IsCoatom M ∧ P ≤ M} := by
  classical
  cases nonempty_fintype ι
  let p := P.colon Set.univ
  have hp : p.IsPrime := hP.isPrime_colon_univ
  refine le_antisymm (le_sInf fun M hM ↦ hM.2) fun x hx ↦ ?_
  rw [eq_sInf_maximal_isPrime_colon_univ hp hP rfl, mem_sInf]
  rintro C ⟨hmax, hPC⟩
  obtain ⟨u, _, rfl⟩ := (maximal_isPrime_colon_univ_iff_eq_rowHyperplane hp).mp hmax
  have hjac : p.jacobson = p := IsJacobsonRing.out inferInstance hp.isRadical
  rw [mem_rowHyperplane, ← hjac, Ideal.jacobson, Ideal.mem_sInf]
  rintro m ⟨hpm, hm⟩
  by_cases hum : u ∈ Submodule.pi Set.univ (fun _ : ι ↦ m)
  · have hm_top : rowHyperplane m u = ⊤ := by
      ext r
      refine ⟨fun _ ↦ mem_top, fun _ ↦ mem_rowHyperplane.mpr ?_⟩
      exact m.sum_mem fun i _ ↦ m.mul_mem_left (r i) (mem_pi.mp hum i trivial)
    exact mem_rowHyperplane.mp (hm_top.symm ▸ mem_top)
  · have hcoatom : IsCoatom (rowHyperplane m u) :=
      isCoatom_iff_exists_rowHyperplane.mpr ⟨m, u, hm, hum, rfl⟩
    have hPle : P ≤ rowHyperplane m u := hPC.trans (rowHyperplane_mono hpm u)
    exact mem_rowHyperplane.mp (Submodule.mem_sInf.mp hx _ ⟨hcoatom, hPle⟩)

end JacobsonCommRing

end MaximalAndCoatoms

/-! ### Non-vacuity and sharpness witnesses over `ℤ` -/

section IntWitnesses

/-- In $\mathbb{Z}^2$, the hyperplane submodule $C_{(2), (1, 0)}$ is a $(2)$-prime submodule. -/
theorem exists_isPrime_fin_two_int :
    ∃ P : Submodule ℤ (Fin 2 → ℤ),
      P.IsPrime ∧ P.colon Set.univ = Ideal.span {(2 : ℤ)} := by
  have hp : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  have hu : ![1, 0] ∉ Submodule.pi Set.univ (fun _ : Fin 2 ↦ Ideal.span {(2 : ℤ)}) := by
    intro hmem
    have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := mem_pi.mp hmem 0 trivial
    rcases Ideal.mem_span_singleton.mp h1 with ⟨k, hk⟩
    omega
  exact ⟨rowHyperplane (Ideal.span {(2 : ℤ)}) ![1, 0],
    isPrime_rowHyperplane hp hu, rowHyperplane_colon_univ_eq hp hu⟩

/-- In $\mathbb{Z}^2$, for $N = \mathrm{span}_{\mathbb{Z}}\{(3, 0), (0, 3)\}$ and
$\mathfrak{p} = (2)$, no $(2)$-prime submodule contains $N$ and $K(N, (2)) = \top$. -/
theorem exists_primeSaturation_eq_top_int :
    let p : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let N : Submodule ℤ (Fin 2 → ℤ) := Submodule.span ℤ {![3, 0], ![0, 3]}
    ∃ hp : p.IsPrime, N ≠ ⊤ ∧ primeSaturation N p hp = ⊤ := by
  intro p N
  have hp : p.IsPrime := (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
  refine ⟨hp, fun htop ↦ ?_, eq_top_iff'.mpr fun r ↦ mem_primeSaturation.mpr ⟨1, ?_, ?_⟩⟩
  · have hmem : ![1, 0] ∈ N := htop ▸ mem_top
    rw [mem_span_pair] at hmem
    rcases hmem with ⟨a, b, hab⟩
    have h0 := congr_fun hab 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
    omega
  · intro h1
    rcases Ideal.mem_span_singleton.mp h1 with ⟨k, hk⟩
    omega
  · rw [one_smul]
    have heq : r = (-(r 0)) • ![3, 0] + (-(r 1)) • ![0, 3] + ![4 * r 0, 4 * r 1] := by
      ext i
      fin_cases i <;> simp <;> ring
    rw [heq]
    refine add_mem (mem_sup_left (add_mem
      (N.smul_mem _ (subset_span (Set.mem_insert _ _)))
      (N.smul_mem _ (subset_span (Set.mem_insert_of_mem _ rfl))))) (mem_sup_right ?_)
    intro i _
    fin_cases i
    · refine Ideal.mem_span_singleton.mpr ⟨2 * r 0, by simp; ring⟩
    · refine Ideal.mem_span_singleton.mpr ⟨2 * r 1, by simp; ring⟩

end IntWitnesses

end Submodule

/-! ### Coatoms and prime intersections over multivariate polynomial rings and quotients -/

namespace MvPolynomial

section PolynomialRowEvaluation

variable {k σ ι : Type*}

section CommSemiringDef

variable [CommSemiring k] [Fintype ι]

/-- Evaluation hyperplane submodule $\{f : \iota \to k[X_\sigma] \mid \sum_i f_i(a) v_i = 0\}$
determined by a point $a : \sigma \to k$ and a direction tuple $v : \iota \to k$. -/
def rowEvaluationSubmodule (a : σ → k) (v : ι → k) :
    Submodule (MvPolynomial σ k) (ι → MvPolynomial σ k) where
  carrier := {f : ι → MvPolynomial σ k | ∑ i : ι, eval a (f i) * v i = 0}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      at hf hg ⊢
    rw [hf, hg, add_zero]
  smul_mem' p {f} hf := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
      ← Finset.mul_sum] at hf ⊢
    rw [hf, mul_zero]

/-- Definitional unfolding of `MvPolynomial.rowEvaluationSubmodule`. -/
theorem rowEvaluationSubmodule_def (a : σ → k) (v : ι → k) :
    (rowEvaluationSubmodule a v : Set (ι → MvPolynomial σ k)) =
      {f : ι → MvPolynomial σ k | ∑ i : ι, eval a (f i) * v i = 0} :=
  rfl

@[simp, grind =]
theorem mem_rowEvaluationSubmodule {a : σ → k} {v : ι → k} {f : ι → MvPolynomial σ k} :
    f ∈ rowEvaluationSubmodule a v ↔ ∑ i : ι, eval a (f i) * v i = 0 :=
  Iff.rfl

end CommSemiringDef

section FieldEvaluation

variable [Field k] [Fintype ι]

/-- Over a field $k$, `MvPolynomial.rowEvaluationSubmodule a v` coincides with
`Submodule.rowHyperplane` at the point ideal $\langle X_s - a_s \rangle$ and constant tuple
$i \mapsto C(v_i)$. -/
theorem rowEvaluationSubmodule_eq_rowHyperplane (a : σ → k) (v : ι → k) :
    rowEvaluationSubmodule a v =
      Submodule.rowHyperplane (Ideal.span (Set.range fun s : σ ↦ X s - C (a s)))
        (fun i : ι ↦ C (v i)) := by
  ext f
  rw [mem_rowEvaluationSubmodule, Submodule.mem_rowHyperplane,
    ← vanishingIdeal_singleton_eq_span_X_sub_C a, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
  simp only [map_sum, map_mul, eval_C]

/-- For every point $a : \sigma \to k$ and nonzero vector $v : \iota \to k$,
`MvPolynomial.rowEvaluationSubmodule a v` is a maximal submodule (coatom) of
$\iota \to k[X_\sigma]$. -/
theorem isCoatom_rowEvaluationSubmodule (a : σ → k) {v : ι → k} (hv : v ≠ 0) :
    IsCoatom (rowEvaluationSubmodule a v) := by
  rw [rowEvaluationSubmodule_eq_rowHyperplane a v]
  have hm : (Ideal.span (Set.range fun s : σ ↦ X s - C (a s))).IsMaximal :=
    isMaximal_span_X_sub_C a
  have hpi : (fun i : ι ↦ (C (v i) : MvPolynomial σ k)) ∉
      Submodule.pi Set.univ
        (fun _ : ι ↦ Ideal.span (Set.range fun s : σ ↦ X s - C (a s))) := by
    intro hmem
    apply hv
    ext i
    have hi := Submodule.mem_pi.mp hmem i trivial
    rw [← vanishingIdeal_singleton_eq_span_X_sub_C a, mem_vanishingIdeal_singleton_iff,
      aeval_eq_eval, eval_C] at hi
    exact hi
  exact Submodule.isCoatom_iff_exists_rowHyperplane.mpr ⟨_, _, hm, hpi, rfl⟩

end FieldEvaluation

section QuotientEvaluation

variable [Field k] [Fintype ι]

/-- Evaluation ring homomorphism $(k[X_\sigma] / J) \to k$ at a point $a$ in the zero locus of
$J$. -/
noncomputable def quotientEvalRingHom {J : Ideal (MvPolynomial σ k)}
    {a : σ → k} (ha : a ∈ zeroLocus k J) :
    (MvPolynomial σ k ⧸ J) →+* k :=
  Ideal.Quotient.lift J (eval a) fun p hp ↦ by
    simpa only [aeval_eq_eval] using ha p hp

/-- Definitional unfolding of `MvPolynomial.quotientEvalRingHom`. -/
theorem quotientEvalRingHom_def {J : Ideal (MvPolynomial σ k)} {a : σ → k}
    (ha : a ∈ zeroLocus k J) :
    quotientEvalRingHom ha =
      Ideal.Quotient.lift J (eval a) fun p hp ↦ by
        simpa only [aeval_eq_eval] using ha p hp :=
  rfl

@[simp, grind =]
theorem quotientEvalRingHom_mk {J : Ideal (MvPolynomial σ k)} {a : σ → k}
    (ha : a ∈ zeroLocus k J) (p : MvPolynomial σ k) :
    quotientEvalRingHom ha (Ideal.Quotient.mk J p) = eval a p :=
  rfl

/-- Evaluation hyperplane submodule $\{g : \iota \to k[X_\sigma]/J \mid \sum_i g_i(a) v_i = 0\}$
for a point $a$ in the zero locus of $J$ and a direction vector $v : \iota \to k$. -/
noncomputable def quotientRowEvaluationSubmodule {J : Ideal (MvPolynomial σ k)}
    {a : σ → k} (ha : a ∈ zeroLocus k J) (v : ι → k) :
    Submodule (MvPolynomial σ k ⧸ J) (ι → MvPolynomial σ k ⧸ J) where
  carrier := {g : ι → MvPolynomial σ k ⧸ J | ∑ i : ι, quotientEvalRingHom ha (g i) * v i = 0}
  zero_mem' := by simp
  add_mem' {g₁ g₂} hg₁ hg₂ := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      at hg₁ hg₂ ⊢
    rw [hg₁, hg₂, add_zero]
  smul_mem' q {g} hg := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
      ← Finset.mul_sum] at hg ⊢
    rw [hg, mul_zero]

/-- Definitional unfolding of `MvPolynomial.quotientRowEvaluationSubmodule`. -/
theorem quotientRowEvaluationSubmodule_def {J : Ideal (MvPolynomial σ k)} {a : σ → k}
    (ha : a ∈ zeroLocus k J) (v : ι → k) :
    (quotientRowEvaluationSubmodule ha v : Set (ι → MvPolynomial σ k ⧸ J)) =
      {g : ι → MvPolynomial σ k ⧸ J | ∑ i : ι, quotientEvalRingHom ha (g i) * v i = 0} :=
  rfl

@[simp, grind =]
theorem mem_quotientRowEvaluationSubmodule {J : Ideal (MvPolynomial σ k)} {a : σ → k}
    {ha : a ∈ zeroLocus k J} {v : ι → k} {g : ι → MvPolynomial σ k ⧸ J} :
    g ∈ quotientRowEvaluationSubmodule ha v ↔ ∑ i : ι, quotientEvalRingHom ha (g i) * v i = 0 :=
  Iff.rfl

/-- Over an algebraically closed field $k$ and finite $\sigma$, $\iota$, the maximal submodules
(coatoms) of $\iota \to (k[X_\sigma] / J)$ are precisely the evaluation hyperplanes
`MvPolynomial.quotientRowEvaluationSubmodule ha v` for $a \in V(J)$ and $v \neq 0$. -/
theorem isCoatom_quotient_iff [IsAlgClosed k] [Finite σ] (J : Ideal (MvPolynomial σ k))
    {M : Submodule (MvPolynomial σ k ⧸ J) (ι → MvPolynomial σ k ⧸ J)} :
    IsCoatom M ↔
      ∃ (a : σ → k) (ha : a ∈ zeroLocus k J) (v : ι → k),
        v ≠ 0 ∧ M = quotientRowEvaluationSubmodule ha v := by
  let q := Ideal.Quotient.mk J
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hJ_le : ∀ {a : σ → k}, a ∈ zeroLocus k J → J ≤ vanishingIdeal k {a} := fun ha ↦
    le_zeroLocus_iff_le_vanishingIdeal.mp (Set.singleton_subset_iff.mpr ha)
  have hcomap_eq : ∀ {a : σ → k}, a ∈ zeroLocus k J →
      ((vanishingIdeal k {a}).map q).comap q = vanishingIdeal k {a} := fun ha ↦ by
    rw [Ideal.comap_map_of_surjective q hq, sup_eq_left]
    intro p hp
    exact hJ_le ha (Ideal.Quotient.eq_zero_iff_mem.mp hp)
  have hquot_eq : ∀ {a : σ → k} (ha : a ∈ zeroLocus k J) (v : ι → k),
      quotientRowEvaluationSubmodule ha v =
        Submodule.rowHyperplane ((vanishingIdeal k {a}).map q) (fun i : ι ↦ q (C (v i))) := by
    intro a ha v
    ext g
    rw [mem_quotientRowEvaluationSubmodule, Submodule.mem_rowHyperplane]
    choose f hf using fun i : ι ↦ hq (g i)
    have hquot : ∀ i : ι, quotientEvalRingHom ha (g i) = eval a (f i) := fun i ↦ by
      rw [← hf i]
      exact quotientEvalRingHom_mk ha (f i)
    simp_rw [hquot, ← hf]
    have hsum : ∑ i : ι, q (f i) * q (C (v i)) = q (∑ i : ι, f i * C (v i)) := by
      simp [map_sum, map_mul]
    rw [hsum]
    have hmem : q (∑ i : ι, f i * C (v i)) ∈ (vanishingIdeal k {a}).map q ↔
        ∑ i : ι, f i * C (v i) ∈ vanishingIdeal k {a} := by
      conv_rhs => rw [← hcomap_eq ha]
      rfl
    rw [hmem, mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
    simp [map_sum, map_mul]
  constructor
  · intro hM
    obtain ⟨m', u, hm', hu, rfl⟩ := Submodule.isCoatom_iff_exists_rowHyperplane.mp hM
    let m : Ideal (MvPolynomial σ k) := m'.comap q
    have hm : m.IsMaximal := Ideal.comap_isMaximal_of_surjective q hq
    let a := (pointEquivMaximalIdeal k σ).symm ⟨m, hm⟩
    have hm_van : m = vanishingIdeal k {a} :=
      (vanishingIdeal_singleton_pointEquivMaximalIdeal_symm ⟨m, hm⟩).symm
    have hm'_map : m' = (vanishingIdeal k {a}).map q := by
      rw [← hm_van]
      exact (Ideal.map_comap_of_surjective q hq m').symm
    have ha_loc : a ∈ zeroLocus k J := by
      rw [← Set.singleton_subset_iff, le_zeroLocus_iff_le_vanishingIdeal, ← hm_van]
      intro p hp
      rw [Ideal.mem_comap]
      simpa only [q, Ideal.Quotient.eq_zero_iff_mem.mpr hp] using m'.zero_mem
    choose r hr using fun i : ι ↦ hq (u i)
    let v : ι → k := fun i ↦ eval a (r i)
    have hsub : ∀ i : ι, u i - q (C (v i)) ∈ m' := fun i ↦ by
      rw [← hr i, ← map_sub]
      have hvan : r i - C (v i) ∈ vanishingIdeal k {a} := by
        rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
        simp [v]
      rw [← hm_van, Ideal.mem_comap] at hvan
      exact hvan
    refine ⟨a, ha_loc, v, ?_, ?_⟩
    · intro hv0
      apply hu
      rw [Submodule.mem_pi]
      intro i _
      have hv_i : v i = 0 := congr_fun hv0 i
      have hu_i := hsub i
      rw [hv_i, map_zero, map_zero, sub_zero] at hu_i
      exact hu_i
    · rw [hquot_eq ha_loc v, ← hm'_map]
      exact Submodule.rowHyperplane_congr hsub
  · rintro ⟨a, ha, v, hv, rfl⟩
    rw [hquot_eq ha v]
    have hm_max : ((vanishingIdeal k {a}).map q).IsMaximal := by
      rcases Ideal.map_eq_top_or_isMaximal_of_surjective q hq
          (vanishingIdeal_singleton_eq_span_X_sub_C a ▸ isMaximal_span_X_sub_C a)
          with htop | hmax
      · exfalso
        have h1 : (1 : MvPolynomial σ k ⧸ J) ∈ (vanishingIdeal k {a}).map q :=
          htop ▸ Submodule.mem_top
        have h1' : (1 : MvPolynomial σ k) ∈ ((vanishingIdeal k {a}).map q).comap q :=
          Ideal.mem_comap.mpr h1
        rw [hcomap_eq ha] at h1'
        exact (vanishingIdeal_singleton_eq_span_X_sub_C a ▸ isMaximal_span_X_sub_C a).ne_top
          ((Ideal.eq_top_iff_one _).mpr h1')
      · exact hmax
    have hpi : (fun i : ι ↦ q (C (v i))) ∉
        Submodule.pi Set.univ (fun _ : ι ↦ (vanishingIdeal k {a}).map q) := by
      intro hmem
      apply hv
      ext i
      have hi : q (C (v i)) ∈ (vanishingIdeal k {a}).map q := Submodule.mem_pi.mp hmem i trivial
      have hi' : C (v i) ∈ ((vanishingIdeal k {a}).map q).comap q := Ideal.mem_comap.mpr hi
      rw [hcomap_eq ha, mem_vanishingIdeal_singleton_iff, aeval_eq_eval, eval_C] at hi'
      exact hi'
    exact Submodule.isCoatom_iff_exists_rowHyperplane.mpr ⟨_, _, hm_max, hpi, rfl⟩

end QuotientEvaluation

end PolynomialRowEvaluation

end MvPolynomial

namespace Submodule

section MvPolynomialCoatoms

variable {k σ ι : Type*} [Field k] [Finite σ]

/-- Over an algebraically closed field $k$ and finite $\sigma, \iota$, the maximal submodules
(coatoms) of $\iota \to k[X_\sigma]$ are precisely the evaluation hyperplanes
`MvPolynomial.rowEvaluationSubmodule a v` for $a : \sigma \to k$ and $v \neq 0$. -/
theorem isCoatom_mvPolynomial_iff_exists_rowEvaluationSubmodule [IsAlgClosed k] [Fintype ι]
    {M : Submodule (MvPolynomial σ k) (ι → MvPolynomial σ k)} :
    IsCoatom M ↔
      ∃ (a : σ → k) (v : ι → k), v ≠ 0 ∧ M = MvPolynomial.rowEvaluationSubmodule a v := by
  constructor
  · intro hM
    obtain ⟨m, u, hm, hu, rfl⟩ := isCoatom_iff_exists_rowHyperplane.mp hM
    let a := (MvPolynomial.pointEquivMaximalIdeal k σ).symm ⟨m, hm⟩
    have hm_eq :
        m = Ideal.span (Set.range fun s : σ ↦ MvPolynomial.X s - MvPolynomial.C (a s)) := by
      rw [← MvPolynomial.vanishingIdeal_singleton_eq_span_X_sub_C a]
      exact (MvPolynomial.vanishingIdeal_singleton_pointEquivMaximalIdeal_symm ⟨m, hm⟩).symm
    let v : ι → k := fun i ↦ MvPolynomial.eval a (u i)
    have huv : ∀ i : ι, u i - MvPolynomial.C (v i) ∈ m := fun i ↦ by
      rw [hm_eq, ← MvPolynomial.vanishingIdeal_singleton_eq_span_X_sub_C a,
        MvPolynomial.mem_vanishingIdeal_singleton_iff, MvPolynomial.aeval_eq_eval]
      simp [v]
    have hv : v ≠ 0 := by
      intro hv0
      apply hu
      rw [mem_pi]
      intro i _
      have hi := huv i
      have hv_i : v i = 0 := congr_fun hv0 i
      simpa [hv_i] using hi
    refine ⟨a, v, hv, ?_⟩
    rw [MvPolynomial.rowEvaluationSubmodule_eq_rowHyperplane a v, ← hm_eq]
    exact rowHyperplane_congr huv
  · rintro ⟨a, v, hv, rfl⟩
    exact MvPolynomial.isCoatom_rowEvaluationSubmodule a hv

/-- Over any field $k$ and finite $\sigma, \iota$, every prime submodule of
$\iota \to k[X_\sigma]$ equals the intersection of all maximal submodules (coatoms) containing
it. -/
theorem IsPrime.eq_sInf_isCoatom_mvPolynomial [Finite ι]
    {P : Submodule (MvPolynomial σ k) (ι → MvPolynomial σ k)} (hP : P.IsPrime) :
    P = sInf {M : Submodule (MvPolynomial σ k) (ι → MvPolynomial σ k) | IsCoatom M ∧ P ≤ M} :=
  hP.eq_sInf_isCoatom_of_isJacobsonRing

end MvPolynomialCoatoms

end Submodule
