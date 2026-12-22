module

public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Basic
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Hyperideal

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Functorial and Direct-Product Hyperideals in Krasner $(m, n)$-Hyperrings

This module develops functorial and Cartesian-product operations on hyperideals of commutative
Krasner $(m, n)$-hyperrings (`CommKrasnerMNHyperring`):

1. **Contraction and extension (`MNHyperideal.comap`, `MNHyperideal.map`)**: preimage contraction
   `comap φ J` along a strong homomorphism `φ : MNHyperringHom A₁ A₂` with radical commutation
   `(comap φ J).rad = comap φ J.rad` and prime preservation `comap_isPrime`, together with direct
   image extension `map φ I = span (φ '' I)` and the Galois connection
   `GaloisConnection (map φ) (comap φ)`.
2. **Binary and indexed product hyperideals (`MNHyperideal.prod`, `MNHyperideal.pi`)**: binary
   direct-product hyperideals `prod Q₁ Q₂` in `A₁ × A₂` with `prod_eq_top_iff`, `prod_ne_top`, and
   `(prod Q₁ Q₂).rad = prod Q₁.rad Q₂.rad`, and indexed direct-product hyperideals `pi Q` in
   `∀ j, A j` with finite-index radical commutation `(pi Q).rad = pi (fun j ↦ (Q j).rad)`.

## Main declarations

- `MNHyperideal.comap`, `MNHyperideal.mem_comap`, `MNHyperideal.comap_rad`,
  `MNHyperideal.comap_isPrime`: hyperideal contraction, radical commutation, and prime pullback.
- `MNHyperideal.map`, `MNHyperideal.map_le_iff_le_comap`, `MNHyperideal.gc_map_comap`: hyperideal
  extension and its Galois connection with `comap`.
- `MNHyperideal.prod`, `MNHyperideal.mem_prod`, `MNHyperideal.prod_eq_top_iff`,
  `MNHyperideal.prod_ne_top`, `MNHyperideal.rad_prod`: binary product hyperideals and radical
  compatibility.
- `MNHyperideal.pi`, `MNHyperideal.mem_pi`, `MNHyperideal.rad_pi`: indexed product hyperideals and
  finite-index radical compatibility.

## References

* Mahdi Anbarloei, *On weakly S-primary hyyperideals*, arXiv:2408.01758 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open CanonicalNAryHypergroup CommKrasnerMNHyperring NAryHyperAdd

namespace MNHyperideal

/-! ### Section 1: Contraction and Extension (`comap`, `map`) -/

section ComapAndMap
variable {A₁ A₂ A₃ : Type*} {m n : ℕ}
  [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
  [CommKrasnerMNHyperring A₃ m n]

/-- Preimage (contraction) of a hyperideal `J` along a strong homomorphism `φ`. -/
def comap (φ : MNHyperringHom A₁ A₂) (J : MNHyperideal A₂) : MNHyperideal A₁ where
  carrier := φ ⁻¹' J
  zero_mem' := by simp [J.zero_mem]
  hadd_mem' v hv z hz := by
    change φ z ∈ J
    refine J.hadd_mem (φ ∘ v) (fun i ↦ hv i) ?_
    rw [← φ.map_hadd]
    exact ⟨z, hz, rfl⟩
  neg_mem' hx := by simp [J.neg_mem hx]
  hmul_mem' i a ha := by
    change φ (hmul a) ∈ J
    rw [φ.map_hmul]
    exact J.hmul_mem i (φ ∘ a) ha

/-- Underlying carrier set of `MNHyperideal.comap φ J`. -/
@[simp] theorem coe_comap (φ : MNHyperringHom A₁ A₂) (J : MNHyperideal A₂) :
    ((comap φ J : MNHyperideal A₁) : Set A₁) = φ ⁻¹' J := rfl

/-- Membership characterization for hyperideal contraction `MNHyperideal.comap`. -/
@[simp, grind =] theorem mem_comap (φ : MNHyperringHom A₁ A₂) (J : MNHyperideal A₂) (x : A₁) :
    x ∈ comap φ J ↔ φ x ∈ J := Iff.rfl

/-- Contraction of `⊤` is `⊤`. -/
@[simp] theorem comap_top (φ : MNHyperringHom A₁ A₂) :
  comap φ (⊤ : MNHyperideal A₂) = ⊤ :=
  SetLike.ext fun _ ↦ Iff.rfl

/-- Contraction along the identity homomorphism is the identity. -/
@[simp] theorem comap_id (J : MNHyperideal A₁) :
    comap (MNHyperringHom.id A₁) J = J :=
  SetLike.ext fun _ ↦ Iff.rfl

/-- Contraction along a composite homomorphism factors as iterated contraction. -/
theorem comap_comp (ψ : MNHyperringHom A₂ A₃) (φ : MNHyperringHom A₁ A₂)
    (J : MNHyperideal A₃) :
    comap (ψ.comp φ) J = comap φ (comap ψ J) :=
  SetLike.ext fun _ ↦ Iff.rfl

/-- Contraction of hyperideals commutes with taking radicals:
`(comap φ J).rad = comap φ J.rad`. -/
theorem comap_rad (φ : MNHyperringHom A₁ A₂) (J : MNHyperideal A₂) :
    (comap φ J).rad = comap φ J.rad := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_rad_iff, mem_comap, φ.map_mpow]

/-- Contraction of a prime hyperideal along a strong homomorphism is prime. -/
theorem comap_isPrime (φ : MNHyperringHom A₁ A₂) {J : MNHyperideal A₂} (hJ : J.IsPrime) :
    (comap φ J).IsPrime := by
  rw [isPrime_iff_mulTwo] at hJ ⊢
  refine ⟨fun htop ↦ hJ.1 ((eq_top_iff_one_mem J).mpr ?_), fun a b hab ↦ ?_⟩
  · have h1 : (1 : A₁) ∈ comap φ J := htop ▸ mem_top 1
    simpa using h1
  · rw [mem_comap, φ.map_mulTwo] at hab
    exact hJ.2 (φ a) (φ b) hab

/-- Direct image (extension) of a hyperideal `I` along a strong homomorphism `φ`. -/
def map (φ : MNHyperringHom A₁ A₂) (I : MNHyperideal A₁) : MNHyperideal A₂ :=
  span (φ '' (I : Set A₁))

/-- Definitional unfolding of `MNHyperideal.map`. -/
lemma map_def (φ : MNHyperringHom A₁ A₂) (I : MNHyperideal A₁) :
    map φ I = span (φ '' (I : Set A₁)) := rfl

/-- Elements of `I` map into `MNHyperideal.map φ I`. -/
theorem mem_map_of_mem (φ : MNHyperringHom A₁ A₂) {I : MNHyperideal A₁} {x : A₁}
    (hx : x ∈ I) : φ x ∈ map φ I :=
  subset_span ⟨x, hx, rfl⟩

/-- Adjointness `map φ I ≤ J ↔ I ≤ comap φ J` between extension and contraction. -/
theorem map_le_iff_le_comap (φ : MNHyperringHom A₁ A₂) (I : MNHyperideal A₁)
    (J : MNHyperideal A₂) :
    map φ I ≤ J ↔ I ≤ comap φ J := by
  rw [map_def, span_le, Set.image_subset_iff]
  rfl

/-- Galois connection between hyperideal extension `map φ` and contraction `comap φ`. -/
theorem gc_map_comap (φ : MNHyperringHom A₁ A₂) : GaloisConnection (map φ) (comap φ) :=
  fun I J ↦ map_le_iff_le_comap φ I J

/-- Monotonicity of hyperideal extension `MNHyperideal.map φ`. -/
theorem map_mono (φ : MNHyperringHom A₁ A₂) {I₁ I₂ : MNHyperideal A₁} (h : I₁ ≤ I₂) :
    map φ I₁ ≤ map φ I₂ :=
  (gc_map_comap φ).monotone_l h

/-- Extension of `⊥` is `⊥`. -/
@[simp] theorem map_bot (φ : MNHyperringHom A₁ A₂) :
    map φ (⊥ : MNHyperideal A₁) = ⊥ :=
  (gc_map_comap φ).l_bot

end ComapAndMap

/-! ### Section 2: Binary and Indexed Product Hyperideals (`prod`, `pi`) -/

section ProdAndPi

private lemma mulTwo_prod {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] (p q : A₁ × A₂) :
    mulTwo p q = (mulTwo p.1 q.1, mulTwo p.2 q.2) := by
  rw [mulTwo_def, hmul_prod, mulTwo_def, mulTwo_def]
  refine Prod.ext (congrArg hmul (funext fun i ↦ ?_)) (congrArg hmul (funext fun i ↦ ?_)) <;>
    · simp only [NAry.twoSlot_apply]; split_ifs <;> rfl

private lemma mpow_prod {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] (p : A₁ × A₂) (k : ℕ) :
    mpow p k = (mpow p.1 k, mpow p.2 k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mpow_succ, ih, mulTwo_prod, ← mpow_succ, ← mpow_succ]

section Prod
variable {A₁ A₂ : Type*} {m n : ℕ}
  [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]

/-- Binary direct product `Q₁ × Q₂` of hyperideals in `A₁ × A₂`. -/
def prod (Q₁ : MNHyperideal A₁) (Q₂ : MNHyperideal A₂) : MNHyperideal (A₁ × A₂) where
  carrier := {p | p.1 ∈ Q₁ ∧ p.2 ∈ Q₂}
  zero_mem' := ⟨Q₁.zero_mem, Q₂.zero_mem⟩
  hadd_mem' v hv z hz := by
    rw [mem_hadd_prod_iff] at hz
    exact ⟨Q₁.hadd_mem _ (fun i ↦ (hv i).1) hz.1, Q₂.hadd_mem _ (fun i ↦ (hv i).2) hz.2⟩
  neg_mem' hx := ⟨Q₁.neg_mem hx.1, Q₂.neg_mem hx.2⟩
  hmul_mem' i a ha := by
    rw [hmul_prod]
    exact ⟨Q₁.hmul_mem i _ ha.1, Q₂.hmul_mem i _ ha.2⟩

/-- Underlying carrier set of `MNHyperideal.prod Q₁ Q₂`. -/
@[simp] theorem coe_prod (Q₁ : MNHyperideal A₁) (Q₂ : MNHyperideal A₂) :
    ((prod Q₁ Q₂ : MNHyperideal (A₁ × A₂)) : Set (A₁ × A₂)) =
      {p | p.1 ∈ Q₁ ∧ p.2 ∈ Q₂} := rfl

/-- Membership characterization for `MNHyperideal.prod`. -/
@[simp, grind =] theorem mem_prod (Q₁ : MNHyperideal A₁) (Q₂ : MNHyperideal A₂) (p : A₁ × A₂) :
    p ∈ prod Q₁ Q₂ ↔ p.1 ∈ Q₁ ∧ p.2 ∈ Q₂ := Iff.rfl

/-- Characterization of when `MNHyperideal.prod Q₁ Q₂` equals `⊤`. -/
@[simp] theorem prod_eq_top_iff (Q₁ : MNHyperideal A₁) (Q₂ : MNHyperideal A₂) :
    prod Q₁ Q₂ = ⊤ ↔ Q₁ = ⊤ ∧ Q₂ = ⊤ := by
  rw [eq_top_iff_one_mem, eq_top_iff_one_mem, eq_top_iff_one_mem]
  exact mem_prod Q₁ Q₂ 1

/-- If at least one factor of `MNHyperideal.prod Q₁ Q₂` is proper, then `prod Q₁ Q₂ ≠ ⊤`. -/
theorem prod_ne_top {Q₁ : MNHyperideal A₁} {Q₂ : MNHyperideal A₂}
    (h : Q₁ ≠ ⊤ ∨ Q₂ ≠ ⊤) : prod Q₁ Q₂ ≠ ⊤ := by
  intro htop
  rw [prod_eq_top_iff] at htop
  exact h.elim (fun h1 ↦ h1 htop.1) (fun h2 ↦ h2 htop.2)

/-- The radical of a binary product hyperideal equals the product of the radicals:
`(prod Q₁ Q₂).rad = prod Q₁.rad Q₂.rad`. -/
theorem rad_prod (Q₁ : MNHyperideal A₁) (Q₂ : MNHyperideal A₂) :
    (prod Q₁ Q₂).rad = prod Q₁.rad Q₂.rad := by
  refine SetLike.ext fun p ↦ ?_
  simp only [mem_rad_iff, mem_prod, mpow_prod]
  refine ⟨fun ⟨u, hu, h1, h2⟩ ↦ ⟨⟨u, hu, h1⟩, ⟨u, hu, h2⟩⟩, ?_⟩
  rintro ⟨⟨u₁, hu₁, hx₁⟩, ⟨u₂, hu₂, hx₂⟩⟩
  exact ⟨u₁ + u₂, by omega, Q₁.mpow_mem_of_le (by omega) hx₁,
    Q₂.mpow_mem_of_le (by omega) hx₂⟩

end Prod

private lemma mulTwo_pi {ι : Type*} {A : ι → Type*} {m n : ℕ}
    [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    (x y : ∀ j, A j) (j : ι) :
    mulTwo x y j = mulTwo (x j) (y j) := by
  rw [mulTwo_def, hmul_pi, mulTwo_def]
  refine congrArg hmul (funext fun i ↦ ?_)
  simp only [NAry.twoSlot_apply]; split_ifs <;> rfl

private lemma mpow_pi {ι : Type*} {A : ι → Type*} {m n : ℕ}
    [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)]
    (x : ∀ j, A j) (k : ℕ) (j : ι) :
    mpow x k j = mpow (x j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mpow_succ, mulTwo_pi, ih, ← mpow_succ]

section Pi
variable {ι : Type*} {A : ι → Type*} {m n : ℕ}
  [∀ j, CommKrasnerMNHyperring (A j) m n] [Fact (2 ≤ m)] [Fact (2 ≤ n)]

/-- Indexed direct product `MNHyperideal.pi Q` of a family of hyperideals `Q j`. -/
def pi (Q : ∀ j, MNHyperideal (A j)) : MNHyperideal (∀ j, A j) where
  carrier := {x | ∀ j, x j ∈ Q j}
  zero_mem' j := (Q j).zero_mem
  hadd_mem' v hv z hz j := by
    rw [mem_hadd_pi_iff] at hz
    exact (Q j).hadd_mem _ (fun i ↦ hv i j) (hz j)
  neg_mem' hx j := (Q j).neg_mem (hx j)
  hmul_mem' i a ha j := by
    rw [hmul_pi]
    exact (Q j).hmul_mem i _ (ha j)

/-- Underlying carrier set of `MNHyperideal.pi Q`. -/
@[simp] theorem coe_pi (Q : ∀ j, MNHyperideal (A j)) :
    ((pi Q : MNHyperideal (∀ j, A j)) : Set (∀ j, A j)) = {x | ∀ j, x j ∈ Q j} := rfl

/-- Membership characterization for `MNHyperideal.pi`. -/
@[simp, grind =] theorem mem_pi (Q : ∀ j, MNHyperideal (A j)) (x : ∀ j, A j) :
    x ∈ pi Q ↔ ∀ j, x j ∈ Q j := Iff.rfl

/-- Characterization of when `MNHyperideal.pi Q` equals `⊤`. -/
@[simp] theorem pi_eq_top_iff (Q : ∀ j, MNHyperideal (A j)) :
    pi Q = ⊤ ↔ ∀ j, Q j = ⊤ := by
  simp_rw [eq_top_iff_one_mem]
  exact mem_pi Q 1

/-- For finite index types `[Finite ι]`, the radical of `MNHyperideal.pi Q` equals the product
of the radicals: `(pi Q).rad = pi (fun j ↦ (Q j).rad)`. -/
theorem rad_pi [Finite ι] (Q : ∀ j, MNHyperideal (A j)) :
    (pi Q).rad = pi (fun j ↦ (Q j).rad) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_rad_iff, mem_pi, mpow_pi]
  refine ⟨fun ⟨u, hu, hux⟩ j ↦ ⟨u, hu, hux j⟩, fun hx ↦ ?_⟩
  choose u hu hux using hx
  refine ⟨max 1 (Finset.univ.sup u), le_max_left _ _, fun j ↦ ?_⟩
  exact (Q j).mpow_mem_of_le
    (le_trans (Finset.le_sup (Finset.mem_univ j)) (le_max_right _ _)) (hux j)

end Pi

end ProdAndPi

end MNHyperideal
