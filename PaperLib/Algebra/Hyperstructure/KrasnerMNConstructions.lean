module

public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperideal
public import Mathlib.Basic.FunLike.Basic

/-!
# Homomorphisms, Quotients, and Direct Products of Krasner $(m, n)$-Hyperrings

This module develops the structural constructions on commutative Krasner `(m, n)`-hyperrings
(`Hyperstructure.CommKrasnerMNHyperring m n R`): good unital homomorphisms and their kernels,
preimages, and surjective images; quotient Krasner `(m, n)`-hyperrings `R / P` modulo a hyperideal
(Mirvakili--Davvaz 2010; Ameri--Norouzi 2013); and arbitrary direct products of commutative
Krasner `(m, n)`-hyperrings with product hyperideals and their radicals (Davvaz 2010).

## Main declarations

- `Hyperstructure.KrasnerMNHom`: good unital homomorphisms between commutative Krasner
  `(m, n)`-hyperrings, with `FunLike`, `KrasnerMNHom.id`, `KrasnerMNHom.comp`,
  `KrasnerMNHom.ker`, `KrasnerMNHom.comap`, and `KrasnerMNHom.map`.
- `Hyperstructure.Hyperideal.quotientSetoid`, `Hyperstructure.QuotientHyperring`,
  `Hyperstructure.QuotientHyperring.mk`,
  `Hyperstructure.QuotientHyperring.instCommKrasnerMNHyperring`,
  `Hyperstructure.QuotientHyperring.mkHom`, `Hyperstructure.QuotientHyperring.mapIdeal`:
  quotient Krasner `(m, n)`-hyperrings, canonical projection homomorphism, and correspondence of
  hyperideals.
- `Hyperstructure.Pi.instCommKrasnerMNHyperring`, `Hyperstructure.piHyperideal`,
  `Hyperstructure.piHyperideal_ne_top_iff`, `Hyperstructure.radical_piHyperideal`:
  direct products of commutative Krasner `(m, n)`-hyperrings and product hyperideals.

## References

* Mahdi Anbarloei, *$\phi$-$(k,n)$-absorbing and $\phi$-$(k,n)$-absorbing primary hyperideals in
  a krasner $(m,n)$-hyperring*, arXiv:2305.00364 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Hyperstructure

/-! ### Section 1: Good Unital Homomorphisms (`KrasnerMNHom`) -/

/-- A good unital homomorphism between commutative Krasner `(m, n)`-hyperrings preserves the
$m$-ary hyperaddition strongly (as a set equality of images), the $n$-ary multiplication, `0`,
and `1`. -/
structure KrasnerMNHom (m n : ℕ) (R₁ R₂ : Type*)
    [CommKrasnerMNHyperring m n R₁] [CommKrasnerMNHyperring m n R₂] where
  /-- The underlying function. -/
  toFun : R₁ → R₂
  /-- Strong preservation of the $m$-ary hyperaddition. -/
  map_hadd' : ∀ a : Fin m → R₁,
    toFun '' CanonicalMAryHypergroup.hadd a = CanonicalMAryHypergroup.hadd (toFun ∘ a)
  /-- Preservation of the $n$-ary multiplication. -/
  map_hmul' : ∀ b : Fin n → R₁,
    toFun (KrasnerMNHyperring.hmul m b) = KrasnerMNHyperring.hmul m (toFun ∘ b)
  /-- Preservation of `0`. -/
  map_zero' : toFun 0 = 0
  /-- Preservation of `1`. -/
  map_one' : toFun 1 = 1

namespace KrasnerMNHom

section Basic
open CanonicalMAryHypergroup CommKrasnerMNHyperring
variable {m n : ℕ} {R₁ R₂ R₃ : Type*}
  [CommKrasnerMNHyperring m n R₁] [CommKrasnerMNHyperring m n R₂]
  [CommKrasnerMNHyperring m n R₃]

instance instFunLike : FunLike (KrasnerMNHom m n R₁ R₂) R₁ R₂ where
  coe h := h.toFun
  coe_injective h₁ h₂ H := by cases h₁; cases h₂; congr

/-- Extensionality for good unital homomorphisms. -/
@[ext]
theorem ext {h₁ h₂ : KrasnerMNHom m n R₁ R₂} (H : ∀ x : R₁, h₁ x = h₂ x) : h₁ = h₂ :=
  DFunLike.ext h₁ h₂ H

/-- The identity homomorphism on a commutative Krasner `(m, n)`-hyperring. -/
def id (R : Type*) [CommKrasnerMNHyperring m n R] : KrasnerMNHom m n R R where
  toFun := _root_.id
  map_hadd' a := by simp
  map_hmul' _ := rfl
  map_zero' := rfl
  map_one' := rfl

/-- Applying the identity homomorphism returns its argument. -/
@[simp]
theorem id_apply {R : Type*} [CommKrasnerMNHyperring m n R] (x : R) :
    id (m := m) (n := n) R x = x := by rfl

/-- Composition of good unital homomorphisms. -/
def comp (g : KrasnerMNHom m n R₂ R₃) (f : KrasnerMNHom m n R₁ R₂) :
    KrasnerMNHom m n R₁ R₃ where
  toFun := g.toFun ∘ f.toFun
  map_hadd' a := by rw [Set.image_comp, f.map_hadd', g.map_hadd']; rfl
  map_hmul' b := by simp only [Function.comp_apply, f.map_hmul', g.map_hmul']; rfl
  map_zero' := by simp only [Function.comp_apply, f.map_zero', g.map_zero']
  map_one' := by simp only [Function.comp_apply, f.map_one', g.map_one']

/-- Applying a composition of homomorphisms. -/
@[simp]
theorem comp_apply (g : KrasnerMNHom m n R₂ R₃) (f : KrasnerMNHom m n R₁ R₂) (x : R₁) :
    g.comp f x = g (f x) := by rfl

/-- A good unital homomorphism preserves `0`. -/
@[simp]
theorem map_zero (h : KrasnerMNHom m n R₁ R₂) : h 0 = 0 := h.map_zero'

/-- A good unital homomorphism preserves `1`. -/
@[simp]
theorem map_one (h : KrasnerMNHom m n R₁ R₂) : h 1 = 1 := h.map_one'

/-- A good unital homomorphism preserves the $m$-ary hyperaddition strongly. -/
@[simp]
theorem map_hadd (h : KrasnerMNHom m n R₁ R₂) (a : Fin m → R₁) :
    h '' CanonicalMAryHypergroup.hadd a = CanonicalMAryHypergroup.hadd (fun i ↦ h (a i)) :=
  h.map_hadd' a

/-- A good unital homomorphism preserves the $n$-ary multiplication. -/
@[simp]
theorem map_hmul (h : KrasnerMNHom m n R₁ R₂) (b : Fin n → R₁) :
    h (KrasnerMNHyperring.hmul m b) = KrasnerMNHyperring.hmul m (fun i ↦ h (b i)) :=
  h.map_hmul' b

/-- A good unital homomorphism preserves the induced binary hyperaddition `binAdd`. -/
@[simp]
theorem map_binAdd (h : KrasnerMNHom m n R₁ R₂) (a b : R₁) :
    h '' binAdd (m := m) a b = binAdd (m := m) (h a) (h b) := by
  rw [binAdd_def, binAdd_def, h.map_hadd]
  congr 1; funext k; simp only [pairPad_apply]; split_ifs <;> simp

/-- A good unital homomorphism preserves additive negation. -/
@[simp]
theorem map_neg (h : KrasnerMNHom m n R₁ R₂) (a : R₁) : h (-a) = -(h a) := by
  have h0 : (0 : R₂) ∈ binAdd (m := m) (h a) (h (-a)) := by
    rw [← h.map_binAdd]
    exact ⟨0, by simpa [binAdd_def] using zero_mem_hadd_neg a, h.map_zero⟩
  exact (zero_mem_binAdd_iff (m := m) (h a) (h (-a))).mp h0

/-- A good unital homomorphism preserves the induced binary multiplication `binMul`. -/
@[simp]
theorem map_binMul (h : KrasnerMNHom m n R₁ R₂) (a b : R₁) :
    h (binMul (m := m) (n := n) a b) = binMul (m := m) (n := n) (h a) (h b) := by
  rw [binMul_def, binMul_def, h.map_hmul]
  congr 1; funext k; simp only [pairPad_apply]; split_ifs <;> simp

/-- A good unital homomorphism preserves binary powers `binPow`. -/
@[simp]
theorem map_binPow (h : KrasnerMNHom m n R₁ R₂) (a : R₁) (t : ℕ) :
    h (binPow (m := m) (n := n) a t) = binPow (m := m) (n := n) (h a) t := by
  induction t with
  | zero => simp
  | succ t ih => simp [binPow_succ, ih]

/-- A good unital homomorphism preserves finite products `finsetProd`. -/
@[simp]
theorem map_finsetProd (h : KrasnerMNHom m n R₁ R₂) {ι : Type*} (s : Finset ι) (f : ι → R₁) :
    h (finsetProd (m := m) (n := n) s f) =
      finsetProd (m := m) (n := n) s (fun i ↦ h (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [finsetProd_insert ha, ih]

/-- A good unital homomorphism preserves iterated $n$-ary products `gIter`. -/
@[simp]
theorem map_gIter (h : KrasnerMNHom m n R₁ R₂) (k : ℕ) (a : Fin (k * (n - 1) + 1) → R₁) :
    h (gIter (m := m) (n := n) k a) = gIter (m := m) (n := n) k (fun i ↦ h (a i)) := by
  rw [gIter_eq_finsetProd, gIter_eq_finsetProd, h.map_finsetProd]

/-- The kernel of a good unital homomorphism as a hyperideal. -/
def ker (h : KrasnerMNHom m n R₁ R₂) : Hyperideal m n R₁ where
  carrier := {x | h x = 0}
  zero_mem' := h.map_zero
  neg_mem' ha := by
    have h0 : h _ = 0 := ha
    simp [h0, neg_zero' (m := m)]
  hadd_mem' {a} ha z hz := by
    have hmem : h z ∈ CanonicalMAryHypergroup.hadd (fun i ↦ h (a i)) := by
      rw [← h.map_hadd]; exact ⟨z, hz, rfl⟩
    have hfun : (fun i ↦ h (a i)) = singlePad (0 : R₂) 0 := by
      funext i; simp [singlePad_apply, show h (a i) = 0 from ha i]
    rw [hfun, hadd_zero, Set.mem_singleton_iff] at hmem
    exact hmem
  hmul_mem' {a} i hi := by
    change h (KrasnerMNHyperring.hmul m a) = 0
    rw [h.map_hmul]
    exact KrasnerMNHyperring.hmul_zero (m := m) _ i hi

/-- Membership criterion for the kernel `h.ker`. -/
@[simp]
theorem mem_ker {h : KrasnerMNHom m n R₁ R₂} {x : R₁} : x ∈ h.ker ↔ h x = 0 := by rfl

/-- The preimage (contraction) of a hyperideal along a good unital homomorphism. -/
def comap (h : KrasnerMNHom m n R₁ R₂) (Q₂ : Hyperideal m n R₂) : Hyperideal m n R₁ where
  carrier := h ⁻¹' (Q₂ : Set R₂)
  zero_mem' := by simp
  neg_mem' ha := by simpa using Q₂.neg_mem ha
  hadd_mem' {a} ha z hz := by
    have hmem : h z ∈ CanonicalMAryHypergroup.hadd (fun i ↦ h (a i)) := by
      rw [← h.map_hadd]; exact ⟨z, hz, rfl⟩
    exact Q₂.hadd_mem ha hmem
  hmul_mem' {a} i hi := by
    change h (KrasnerMNHyperring.hmul m a) ∈ Q₂
    rw [h.map_hmul]
    exact Q₂.hmul_mem i hi

/-- Membership criterion for `h.comap Q₂`. -/
@[simp]
theorem mem_comap {h : KrasnerMNHom m n R₁ R₂} {Q₂ : Hyperideal m n R₂} {x : R₁} :
    x ∈ h.comap Q₂ ↔ h x ∈ Q₂ := by rfl

/-- Preimage of hyperideals is monotone. -/
theorem comap_mono (h : KrasnerMNHom m n R₁ R₂) {Q₂ Q₂' : Hyperideal m n R₂} (hQ : Q₂ ≤ Q₂') :
    h.comap Q₂ ≤ h.comap Q₂' :=
  fun _ hx ↦ hQ hx

/-- The preimage of a proper hyperideal under a good unital homomorphism is proper. -/
theorem comap_ne_top (h : KrasnerMNHom m n R₁ R₂) {Q₂ : Hyperideal m n R₂} (hQ : Q₂ ≠ ⊤) :
    h.comap Q₂ ≠ ⊤ := by
  rw [Hyperideal.ne_top_iff_one_not_mem] at hQ ⊢
  simpa [mem_comap] using hQ

/-- Preimage commutes with taking radicals. -/
theorem comap_radical (h : KrasnerMNHom m n R₁ R₂) (Q₂ : Hyperideal m n R₂) :
    h.comap Q₂.radical = (h.comap Q₂).radical := by
  ext x
  simp only [mem_comap, Hyperideal.mem_radical_iff_binPow, map_binPow]

/-- The image of a hyperideal under a surjective good unital homomorphism. -/
def map (h : KrasnerMNHom m n R₁ R₂) (hs : Function.Surjective h)
    (Q₁ : Hyperideal m n R₁) : Hyperideal m n R₂ where
  carrier := h '' (Q₁ : Set R₁)
  zero_mem' := ⟨0, Q₁.zero_mem, h.map_zero⟩
  neg_mem' := by rintro _ ⟨a, ha, rfl⟩; exact ⟨-a, Q₁.neg_mem ha, h.map_neg a⟩
  hadd_mem' {b} hb z hz := by
    have hex : ∀ i, ∃ a : R₁, a ∈ Q₁ ∧ h a = b i := hb
    choose a haQ hab using hex
    have hfun : (fun i ↦ h (a i)) = b := funext hab
    rw [← hfun, ← h.map_hadd] at hz
    rcases hz with ⟨w, hw, rfl⟩
    exact ⟨w, Q₁.hadd_mem haQ hw, rfl⟩
  hmul_mem' {b} i hi := by
    rcases hi with ⟨a₀, ha₀, hba₀⟩
    choose a ha using fun j ↦ hs (b j)
    let a' : Fin n → R₁ := Function.update a i a₀
    have hfun : (fun j ↦ h (a' j)) = b := by
      funext j
      by_cases hji : j = i
      · subst hji; simpa [a'] using hba₀
      · simp [a', hji, ha j]
    refine ⟨KrasnerMNHyperring.hmul m a', Q₁.hmul_mem i (by simpa [a'] using ha₀), ?_⟩
    rw [h.map_hmul, hfun]

/-- Membership criterion for `h.map hs Q₁`. -/
@[simp]
theorem mem_map {h : KrasnerMNHom m n R₁ R₂} {hs : Function.Surjective h}
    {Q₁ : Hyperideal m n R₁} {y : R₂} :
    y ∈ h.map hs Q₁ ↔ ∃ x ∈ Q₁, h x = y := by rfl

/-- Image of hyperideals is monotone. -/
theorem map_mono (h : KrasnerMNHom m n R₁ R₂) (hs : Function.Surjective h)
    {Q₁ Q₁' : Hyperideal m n R₁} (hQ : Q₁ ≤ Q₁') : h.map hs Q₁ ≤ h.map hs Q₁' := by
  rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hQ hx, rfl⟩

/-- If `h.ker ≤ Q₁`, then pulling back `h.map hs Q₁` recovers `Q₁`. -/
theorem comap_map_eq_of_ker_le (h : KrasnerMNHom m n R₁ R₂) (hs : Function.Surjective h)
    {Q₁ : Hyperideal m n R₁} (hker : h.ker ≤ Q₁) :
    h.comap (h.map hs Q₁) = Q₁ := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ⟨x, hx, rfl⟩)
  rcases mem_map.mp (mem_comap.mp hx) with ⟨y, hyQ, hyx⟩
  have h0 : (0 : R₂) ∈ h '' binAdd (m := m) x (-y) := by
    rw [h.map_binAdd, h.map_neg, hyx]
    simpa [binAdd_def] using zero_mem_hadd_neg (m := m) (h x)
  rcases h0 with ⟨z, hz, hz0⟩
  exact Q₁.mem_of_binAdd_mem_left hz (hker hz0) (Q₁.neg_mem hyQ)

/-- If `h.ker ≤ Q₁` and `Q₁` is proper, then `h.map hs Q₁` is proper. -/
theorem map_ne_top_of_ker_le (h : KrasnerMNHom m n R₁ R₂) (hs : Function.Surjective h)
    {Q₁ : Hyperideal m n R₁} (hker : h.ker ≤ Q₁) (hQ : Q₁ ≠ ⊤) :
    h.map hs Q₁ ≠ ⊤ := by
  rw [Hyperideal.ne_top_iff_one_not_mem] at hQ ⊢
  intro h1
  apply hQ
  have h1' : (1 : R₁) ∈ h.comap (h.map hs Q₁) := by simpa [mem_comap] using h1
  rwa [h.comap_map_eq_of_ker_le hs hker] at h1'

/-- The image of a radical is contained in the radical of the image. -/
theorem map_radical_le (h : KrasnerMNHom m n R₁ R₂) (hs : Function.Surjective h)
    (Q₁ : Hyperideal m n R₁) : h.map hs Q₁.radical ≤ (h.map hs Q₁).radical := by
  rintro _ ⟨x, hx, rfl⟩
  rcases Hyperideal.mem_radical_iff_binPow.mp hx with ⟨t, ht, hpow⟩
  exact Hyperideal.mem_radical_iff_binPow.mpr ⟨t, ht, ⟨_, hpow, h.map_binPow x t⟩⟩

/-- If `h.ker ≤ Q₁`, then the surjective image of `Q₁.radical` equals `(h.map hs Q₁).radical`. -/
theorem map_radical_eq_of_ker_le (h : KrasnerMNHom m n R₁ R₂) (hs : Function.Surjective h)
    {Q₁ : Hyperideal m n R₁} (hker : h.ker ≤ Q₁) :
    h.map hs Q₁.radical = (h.map hs Q₁).radical := by
  refine le_antisymm (h.map_radical_le hs Q₁) (fun y hy ↦ ?_)
  rcases hs y with ⟨x, rfl⟩
  have hx : x ∈ h.comap (h.map hs Q₁).radical := hy
  rw [h.comap_radical, h.comap_map_eq_of_ker_le hs hker] at hx
  exact ⟨x, hx, rfl⟩

end Basic
end KrasnerMNHom

/-! ### Section 2: Quotient Krasner $(m, n)$-Hyperring -/

namespace Hyperideal

section QuotientSetoid
open CanonicalMAryHypergroup CommKrasnerMNHyperring
variable {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]

/-- The congruence relation on `R` modulo a hyperideal `P`: `x ≈ y` iff `∃ p ∈ P, x ∈ binAdd y p`.
-/
def quotientSetoid (P : Hyperideal m n R) : Setoid R where
  r x y := ∃ p ∈ P, x ∈ binAdd (m := m) y p
  iseqv :=
    { refl := fun _ ↦ ⟨0, P.zero_mem, by simp⟩
      symm := fun ⟨p, hp, hxy⟩ ↦ ⟨-p, P.neg_mem hp, binAdd_rev_left hxy⟩
      trans := fun {x y z} ⟨p₁, hp₁, hxy⟩ ⟨p₂, hp₂, hyz⟩ ↦ by
        have h1 : x ∈ ⋃ w ∈ binAdd (m := m) z p₂, binAdd (m := m) w p₁ := Set.mem_biUnion hyz hxy
        rw [binAdd_assoc] at h1
        rcases Set.mem_iUnion₂.mp h1 with ⟨p, hp, hxp⟩
        exact ⟨p, P.binAdd_mem hp₂ hp₁ hp, hxp⟩ }

lemma quotientSetoid_r_iff {P : Hyperideal m n R} {x y : R} :
    P.quotientSetoid.r x y ↔ ∃ p ∈ P, x ∈ binAdd (m := m) y p := by rfl

/-- Equivalence of `P.quotientSetoid.r x y` with `∃ p ∈ P, p ∈ binAdd x (-y)`. -/
theorem quotientSetoid_iff_binAdd_neg {P : Hyperideal m n R} {x y : R} :
    P.quotientSetoid.r x y ↔ ∃ p ∈ P, p ∈ binAdd (m := m) x (-y) := by
  rw [quotientSetoid_r_iff]
  constructor
  · rintro ⟨p, hp, hxy⟩
    exact ⟨p, hp, binAdd_rev_right hxy⟩
  · rintro ⟨p, hp, hpx⟩
    have hx : x ∈ binAdd (m := m) p (-(-y)) := binAdd_rev_left hpx
    rw [neg_neg' (m := m), binAdd_comm] at hx
    exact ⟨p, hp, hx⟩

/-- Equivalence of `P.quotientSetoid.r x y` with equality of cosets `binAddSet {x} P`. -/
theorem quotientSetoid_iff_coset_eq {P : Hyperideal m n R} {x y : R} :
    P.quotientSetoid.r x y ↔
      binAddSet (m := m) {x} (P : Set R) = binAddSet (m := m) {y} (P : Set R) := by
  have hmem : ∀ a z : R, z ∈ binAddSet (m := m) {a} (P : Set R) ↔ P.quotientSetoid.r z a := by
    intro a z
    simp [mem_binAddSet, quotientSetoid_r_iff]
  constructor
  · intro hxy
    ext z
    rw [hmem, hmem]
    exact ⟨fun hzx ↦ P.quotientSetoid.trans hzx hxy,
      fun hzy ↦ P.quotientSetoid.trans hzy (P.quotientSetoid.symm hxy)⟩
  · intro heq
    have hx : x ∈ binAddSet (m := m) {x} (P : Set R) :=
      (hmem x x).mpr (P.quotientSetoid.refl x)
    rw [heq, hmem] at hx
    exact hx

/-- The coset `binAddSet {x} P` agrees with the $m$-ary setwise hyperaddition
`haddSet (pairPad {0} {x} P)`. -/
theorem binAddSet_singleton_eq_haddSet (P : Hyperideal m n R) (x : R) :
    binAddSet (m := m) {x} (P : Set R) =
      haddSet (m := m) (pairPad (m := m) ({0} : Set R) {x} (P : Set R)) := by
  have hm := CanonicalMAryHypergroup.two_le (m := m) (H := R)
  ext z
  simp only [mem_binAddSet, Set.mem_singleton_iff, exists_eq_left, SetLike.mem_coe, mem_haddSet]
  constructor
  · rintro ⟨p, hp, hz⟩
    refine ⟨pairPad (0 : R) x p, fun i ↦ ?_, by simpa [binAdd_def] using hz⟩
    simp only [pairPad_apply]
    split_ifs <;> simp [hp]
  · rintro ⟨a, ha, hz⟩
    have ha0 : a ⟨0, by omega⟩ = x := by
      simpa [pairPad_apply] using ha ⟨0, by omega⟩
    have ha1 : a ⟨1, by omega⟩ ∈ P := by
      simpa [pairPad_apply] using ha ⟨1, by omega⟩
    have ha_eq : a = pairPad (0 : R) x (a ⟨1, by omega⟩) := by
      funext k
      simp only [pairPad_apply]
      by_cases h0 : k.val = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext h0
        rw [hk, ha0]; simp
      · by_cases h1 : k.val = 1
        · have hk : k = ⟨1, by omega⟩ := Fin.ext h1
          rw [hk]; simp
        · have hk := ha k
          simp only [pairPad_apply, h0, h1, ↓reduceIte, Set.mem_singleton_iff] at hk
          simp [h0, h1, hk]
    rw [ha_eq] at hz
    exact ⟨a ⟨1, by omega⟩, ha1, by simpa [binAdd_def] using hz⟩

end QuotientSetoid
end Hyperideal

/-- The quotient of a commutative Krasner `(m, n)`-hyperring `R` by a hyperideal `P`. -/
def QuotientHyperring {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]
    (P : Hyperideal m n R) : Type _ :=
  Quotient P.quotientSetoid

namespace QuotientHyperring

section QuotientStruct
open CanonicalMAryHypergroup CommKrasnerMNHyperring
variable {m n : ℕ} {R : Type*} [CommKrasnerMNHyperring m n R]

/-- The canonical projection `R → QuotientHyperring P`. -/
def mk (P : Hyperideal m n R) (r : R) : QuotientHyperring P :=
  Quotient.mk P.quotientSetoid r

/-- Surjectivity of the canonical quotient projection `mk P`. -/
theorem mk_surjective (P : Hyperideal m n R) : Function.Surjective (mk P) :=
  fun q ↦ Quotient.inductionOn q fun r ↦ ⟨r, rfl⟩

/-- Equality criterion in `QuotientHyperring P`. -/
theorem mk_eq_iff {P : Hyperideal m n R} {x y : R} :
    mk P x = mk P y ↔ ∃ p ∈ P, x ∈ binAdd (m := m) y p :=
  Quotient.eq (r := P.quotientSetoid)

private lemma hadd_perturb_of_mk_eq (P : Hyperideal m n R) {a a' : Fin m → R}
    (h : ∀ i, mk P (a' i) = mk P (a i)) {w' : R} (hw' : w' ∈ CanonicalMAryHypergroup.hadd a') :
    ∃ w ∈ CanonicalMAryHypergroup.hadd a, ∃ d ∈ P, w' ∈ binAdd (m := m) w d := by
  have hstep : ∀ r (hr : r ≤ m) (u' : R),
      u' ∈ CanonicalMAryHypergroup.hadd (fun k : Fin m ↦ if k.val < r then a' k else 0) →
      ∃ u ∈ CanonicalMAryHypergroup.hadd (fun k : Fin m ↦ if k.val < r then a k else 0),
        ∃ d ∈ P, u' ∈ binAdd (m := m) u d := by
    intro r
    induction r with
    | zero =>
      intro _ u' hu'
      have hfun : ∀ f : Fin m → R,
          (fun k : Fin m ↦ if k.val < 0 then f k else (0 : R)) = singlePad (0 : R) 0 :=
        fun _ ↦ funext fun k ↦ by simp [singlePad_apply]
      rw [hfun a', hadd_zero, Set.mem_singleton_iff] at hu'
      rw [hfun a, hadd_zero]
      exact ⟨0, Set.mem_singleton 0, 0, P.zero_mem, by simp [hu']⟩
    | succ r ih =>
      intro hr u' hu'
      rw [hadd_prefix_succ a' r (by omega)] at hu'
      rcases Set.mem_iUnion₂.mp hu' with ⟨y', hy', hu'y'⟩
      rcases ih (by omega) y' hy' with ⟨y, hy, d₁, hd₁, hy'd₁⟩
      rcases mk_eq_iff.mp (h ⟨r, by omega⟩) with ⟨d₂, hd₂, ha'r⟩
      have h1 : u' ∈ ⋃ v ∈ binAdd (m := m) y d₁, binAdd (m := m) v (a' ⟨r, by omega⟩) :=
        Set.mem_biUnion hy'd₁ hu'y'
      rw [binAdd_assoc] at h1
      rcases Set.mem_iUnion₂.mp h1 with ⟨v, hv, hu'v⟩
      rw [binAdd_comm] at hv
      have h2 : v ∈ ⋃ t ∈ binAdd (m := m) (a ⟨r, by omega⟩) d₂, binAdd (m := m) t d₁ :=
        Set.mem_biUnion ha'r hv
      rw [binAdd_assoc] at h2
      rcases Set.mem_iUnion₂.mp h2 with ⟨d, hd, hvd⟩
      have h3 : u' ∈ ⋃ t ∈ binAdd (m := m) (a ⟨r, by omega⟩) d, binAdd (m := m) y t :=
        Set.mem_biUnion hvd hu'v
      rw [← binAdd_assoc] at h3
      rcases Set.mem_iUnion₂.mp h3 with ⟨u, hu, hu'u⟩
      rw [hadd_prefix_succ a r (by omega)]
      exact ⟨u, Set.mem_biUnion hy hu, d, P.binAdd_mem hd₂ hd₁ hd, hu'u⟩
  have heq : ∀ f : Fin m → R, (fun k : Fin m ↦ if k.val < m then f k else (0 : R)) = f :=
    fun f ↦ funext fun k ↦ by simp [k.isLt]
  have hw'' :
      w' ∈ CanonicalMAryHypergroup.hadd (fun k : Fin m ↦ if k.val < m then a' k else 0) := by
    rwa [heq]
  rcases hstep m le_rfl w' hw'' with ⟨w, hw, d, hd, hmem⟩
  rw [heq] at hw
  exact ⟨w, hw, d, hd, hmem⟩

private lemma hmul_mk_congr (P : Hyperideal m n R) {a a' : Fin n → R}
    (h : ∀ i, mk P (a' i) = mk P (a i)) :
    mk P (KrasnerMNHyperring.hmul m a') = mk P (KrasnerMNHyperring.hmul m a) := by
  rw [hmul_eq_finsetProd, hmul_eq_finsetProd, mk_eq_iff]
  exact P.finsetProd_mem_binAdd_of_perturb Finset.univ a a' fun i _ ↦ mk_eq_iff.mp (h i)

private lemma qNeg_well_defined (P : Hyperideal m n R) {x y : R}
    (hxy : P.quotientSetoid.r x y) : mk P (-x) = mk P (-y) := by
  rcases Hyperideal.quotientSetoid_r_iff.mp hxy with ⟨p, hp, hmem⟩
  rw [mk_eq_iff]
  have hneg : -x ∈ binAdd (m := m) (-y) (-p) := by
    rw [binAdd_def] at hmem ⊢
    have hm' : -x ∈ (fun w ↦ -w) '' CanonicalMAryHypergroup.hadd (pairPad (0 : R) y p) :=
      ⟨x, hmem, rfl⟩
    rw [image_neg_hadd] at hm'
    convert hm' using 2
    funext k; simp only [pairPad_apply]
    split_ifs
    · rfl
    · rfl
    · exact (neg_zero' (m := m)).symm
  exact ⟨-p, P.neg_mem hp, hneg⟩

private lemma qHadd_mk_aux (P : Hyperideal m n R) (a : Fin m → R) :
    {z | ∃ a' : Fin m → R, (∀ i, mk P (a' i) = mk P (a i)) ∧
      ∃ w ∈ CanonicalMAryHypergroup.hadd a', mk P w = z} =
      mk P '' CanonicalMAryHypergroup.hadd a := by
  ext z
  constructor
  · rintro ⟨a', ha', w', hw', rfl⟩
    rcases hadd_perturb_of_mk_eq P ha' hw' with ⟨w, hw, d, hd, hmem⟩
    exact ⟨w, hw, (mk_eq_iff.mpr ⟨d, hd, hmem⟩).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨a, fun _ ↦ rfl, w, hw, rfl⟩

private lemma qHmul_mk_aux (P : Hyperideal m n R) (a : Fin n → R) :
    mk P (KrasnerMNHyperring.hmul m
      (fun i ↦ Classical.choose (mk_surjective P (mk P (a i))))) =
      mk P (KrasnerMNHyperring.hmul m a) :=
  hmul_mk_congr P fun i ↦ Classical.choose_spec (mk_surjective P (mk P (a i)))

private lemma qNeg_mk_aux (P : Hyperideal m n R) (r : R) :
    mk P (-(Classical.choose (mk_surjective P (mk P r)))) = mk P (-r) :=
  qNeg_well_defined P (mk_eq_iff.mp (Classical.choose_spec (mk_surjective P (mk P r))))

/-- The quotient `QuotientHyperring P` carries a canonical commutative Krasner
`(m, n)`-hyperring structure. -/
noncomputable instance instCommKrasnerMNHyperring (P : Hyperideal m n R) :
    CommKrasnerMNHyperring m n (QuotientHyperring P) where
  zero := mk P 0
  neg q := mk P (-(Classical.choose (mk_surjective P q)))
  one := mk P 1
  two_le := CanonicalMAryHypergroup.two_le (m := m) (H := R)
  hadd q := {z | ∃ a : Fin m → R, (∀ i, mk P (a i) = q i) ∧
    ∃ w ∈ CanonicalMAryHypergroup.hadd a, mk P w = z}
  hadd_nonempty q := by
    choose a ha using fun i ↦ mk_surjective P (q i)
    have hq : q = mk P ∘ a := funext fun i ↦ (ha i).symm
    rw [hq, show {z | ∃ a' : Fin m → R, (∀ i, mk P (a' i) = (mk P ∘ a) i) ∧
      ∃ w ∈ CanonicalMAryHypergroup.hadd a', mk P w = z} =
        mk P '' CanonicalMAryHypergroup.hadd a from qHadd_mk_aux P a]
    exact (hadd_nonempty a).image _
  hadd_comm q σ := by
    choose a ha using fun i ↦ mk_surjective P (q i)
    have hq : q = mk P ∘ a := funext fun i ↦ (ha i).symm
    rw [hq]
    exact (qHadd_mk_aux P (a ∘ σ)).trans
      ((congrArg (mk P '' ·) (hadd_comm a σ)).trans (qHadd_mk_aux P a).symm)
  hadd_assoc x i j := by
    choose a ha using fun k ↦ mk_surjective P (x k)
    have hx : x = mk P ∘ a := funext fun k ↦ (ha k).symm
    let qf : (Fin m → QuotientHyperring P) → Set (QuotientHyperring P) :=
      fun q ↦ {z | ∃ b : Fin m → R, (∀ k, mk P (b k) = q k) ∧
        ∃ w ∈ CanonicalMAryHypergroup.hadd b, mk P w = z}
    have hqf : ∀ b : Fin m → R, qf (mk P ∘ b) = mk P '' CanonicalMAryHypergroup.hadd b :=
      fun b ↦ qHadd_mk_aux P b
    have hslice : ∀ s : Fin m,
        sliceApply qf (mk P ∘ a) s = mk P '' sliceApply CanonicalMAryHypergroup.hadd a s := by
      intro s
      ext z
      rw [mem_sliceApply]
      constructor
      · rintro ⟨y, hy, hz⟩
        have hinner : (fun r : Fin m ↦ (mk P ∘ a) ⟨s.val + r.val, by omega⟩) =
            mk P ∘ fun r : Fin m ↦ a ⟨s.val + r.val, by omega⟩ := rfl
        rw [hinner, hqf] at hy
        rcases hy with ⟨u, hu, rfl⟩
        have houter : (fun k : Fin m ↦
            if k.val < s.val then (mk P ∘ a) ⟨k.val, by omega⟩
            else if k.val = s.val then mk P u
            else (mk P ∘ a) ⟨k.val + m - 1, by omega⟩) =
            mk P ∘ fun k : Fin m ↦
              if k.val < s.val then a ⟨k.val, by omega⟩
              else if k.val = s.val then u
              else a ⟨k.val + m - 1, by omega⟩ := by
          funext k; simp only [Function.comp_apply]; split_ifs <;> rfl
        rw [houter, hqf] at hz
        rcases hz with ⟨w, hw, rfl⟩
        exact ⟨w, mem_sliceApply.mpr ⟨u, hu, hw⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        rcases mem_sliceApply.mp hw with ⟨u, hu, hwu⟩
        refine ⟨mk P u, ?_, ?_⟩
        · have hinner : (fun r : Fin m ↦ (mk P ∘ a) ⟨s.val + r.val, by omega⟩) =
              mk P ∘ fun r : Fin m ↦ a ⟨s.val + r.val, by omega⟩ := rfl
          rw [hinner, hqf]
          exact ⟨u, hu, rfl⟩
        · have houter : (fun k : Fin m ↦
              if k.val < s.val then (mk P ∘ a) ⟨k.val, by omega⟩
              else if k.val = s.val then mk P u
              else (mk P ∘ a) ⟨k.val + m - 1, by omega⟩) =
              mk P ∘ fun k : Fin m ↦
                if k.val < s.val then a ⟨k.val, by omega⟩
                else if k.val = s.val then u
                else a ⟨k.val + m - 1, by omega⟩ := by
            funext k; simp only [Function.comp_apply]; split_ifs <;> rfl
          rw [houter, hqf]
          exact ⟨w, hwu, rfl⟩
    change sliceApply qf x i = sliceApply qf x j
    rw [hx, hslice i, hslice j, hadd_assoc a i j]
  hadd_zero q := by
    rcases mk_surjective P q with ⟨a, rfl⟩
    have hpad : singlePad (m := m) (mk P 0) (mk P a) = mk P ∘ singlePad (m := m) (0 : R) a := by
      funext k; simp only [singlePad_apply, Function.comp_apply]; split_ifs <;> rfl
    change {z | ∃ b : Fin m → R, (∀ i, mk P (b i) = singlePad (m := m) (mk P 0) (mk P a) i) ∧
      ∃ w ∈ CanonicalMAryHypergroup.hadd b, mk P w = z} = {mk P a}
    rw [hpad]
    exact (qHadd_mk_aux P (singlePad (0 : R) a)).trans (by rw [hadd_zero, Set.image_singleton])
  zero_mem_hadd_neg q := by
    rcases mk_surjective P q with ⟨a, rfl⟩
    have hpad : pairPad (m := m) (mk P 0) (mk P a)
        (mk P (-(Classical.choose (mk_surjective P (mk P a))))) =
        mk P ∘ pairPad (m := m) (0 : R) a (-a) := by
      funext k; simp only [pairPad_apply, Function.comp_apply, qNeg_mk_aux]; split_ifs <;> rfl
    change mk P 0 ∈ {z | ∃ b : Fin m → R,
      (∀ i, mk P (b i) = pairPad (m := m) (mk P 0) (mk P a)
        (mk P (-(Classical.choose (mk_surjective P (mk P a))))) i) ∧
      ∃ w ∈ CanonicalMAryHypergroup.hadd b, mk P w = z}
    rw [hpad, show {z | ∃ b : Fin m → R, (∀ i, mk P (b i) = (mk P ∘ pairPad (0 : R) a (-a)) i) ∧
      ∃ w ∈ CanonicalMAryHypergroup.hadd b, mk P w = z} =
        mk P '' CanonicalMAryHypergroup.hadd (pairPad (0 : R) a (-a)) from
      qHadd_mk_aux P (pairPad (0 : R) a (-a))]
    exact ⟨0, zero_mem_hadd_neg a, rfl⟩
  neg_unique q₁ q₂ h := by
    rcases mk_surjective P q₁ with ⟨a, rfl⟩
    rcases mk_surjective P q₂ with ⟨b, rfl⟩
    have hpad : pairPad (m := m) (mk P 0) (mk P a) (mk P b) =
        mk P ∘ pairPad (m := m) (0 : R) a b := by
      funext k; simp only [pairPad_apply, Function.comp_apply]; split_ifs <;> rfl
    change mk P 0 ∈ {z | ∃ c : Fin m → R,
      (∀ i, mk P (c i) = pairPad (m := m) (mk P 0) (mk P a) (mk P b) i) ∧
      ∃ w ∈ CanonicalMAryHypergroup.hadd c, mk P w = z} at h
    rw [hpad, show {z | ∃ c : Fin m → R, (∀ i, mk P (c i) = (mk P ∘ pairPad (0 : R) a b) i) ∧
      ∃ w ∈ CanonicalMAryHypergroup.hadd c, mk P w = z} =
        mk P '' CanonicalMAryHypergroup.hadd (pairPad (0 : R) a b) from
      qHadd_mk_aux P (pairPad (0 : R) a b)] at h
    rcases h with ⟨w, hw, hw0⟩
    rcases mk_eq_iff.mp hw0 with ⟨p, hp, hwp⟩
    rw [zero_binAdd, Set.mem_singleton_iff] at hwp
    have hwP : w ∈ P := hwp ▸ hp
    have hb : b ∈ binAdd (m := m) (-a) w := by
      rw [binAdd_comm]
      exact binAdd_rev_right (by simpa [binAdd_def] using hw)
    change mk P b = mk P (-(Classical.choose (mk_surjective P (mk P a))))
    rw [qNeg_mk_aux]
    exact mk_eq_iff.mpr ⟨w, hwP, hb⟩
  hadd_rev q x i hq := by
    rcases mk_surjective P q with ⟨a, rfl⟩
    choose b hb using fun j ↦ mk_surjective P (x j)
    have hx : x = mk P ∘ b := funext fun j ↦ (hb j).symm
    change mk P a ∈ {z | ∃ c : Fin m → R, (∀ j, mk P (c j) = x j) ∧
      ∃ w ∈ CanonicalMAryHypergroup.hadd c, mk P w = z} at hq
    rw [hx, show {z | ∃ c : Fin m → R, (∀ j, mk P (c j) = (mk P ∘ b) j) ∧
      ∃ w ∈ CanonicalMAryHypergroup.hadd c, mk P w = z} =
        mk P '' CanonicalMAryHypergroup.hadd b from qHadd_mk_aux P b] at hq
    rcases hq with ⟨w, hw, hwa⟩
    let qn : QuotientHyperring P → QuotientHyperring P :=
      fun u ↦ mk P (-(Classical.choose (mk_surjective P u)))
    have hupd : Function.update (fun j ↦ qn (x j)) i (mk P a) =
        mk P ∘ Function.update (fun j ↦ -(b j)) i w := by
      funext j
      by_cases hji : j = i
      · subst hji; simpa using hwa.symm
      · rw [Function.update_of_ne hji, Function.comp_apply, Function.update_of_ne hji, ← hb j]
        exact qNeg_mk_aux P (b j)
    change x i ∈ {z | ∃ c : Fin m → R,
      (∀ j, mk P (c j) = Function.update (fun j ↦ qn (x j)) i (mk P a) j) ∧
      ∃ u ∈ CanonicalMAryHypergroup.hadd c, mk P u = z}
    rw [hupd, show {z | ∃ c : Fin m → R,
      (∀ j, mk P (c j) = (mk P ∘ Function.update (fun j ↦ -(b j)) i w) j) ∧
      ∃ u ∈ CanonicalMAryHypergroup.hadd c, mk P u = z} =
        mk P '' CanonicalMAryHypergroup.hadd (Function.update (fun j ↦ -(b j)) i w) from
      qHadd_mk_aux P (Function.update (fun j ↦ -(b j)) i w)]
    exact ⟨b i, hadd_rev w b i hw, hb i⟩
  two_le_mul := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R)
  hmul q := mk P (KrasnerMNHyperring.hmul m (fun i ↦ Classical.choose (mk_surjective P (q i))))
  hmul_assoc x i j := by
    choose a ha using fun k ↦ mk_surjective P (x k)
    have hx : x = mk P ∘ a := funext fun k ↦ (ha k).symm
    let qg : (Fin n → QuotientHyperring P) → QuotientHyperring P :=
      fun q ↦ mk P (KrasnerMNHyperring.hmul m (fun k ↦ Classical.choose (mk_surjective P (q k))))
    have hqg : ∀ b : Fin n → R, qg (mk P ∘ b) = mk P (KrasnerMNHyperring.hmul m b) :=
      fun b ↦ qHmul_mk_aux P b
    have hslice : ∀ s : Fin n,
        mulSliceApply qg (mk P ∘ a) s =
          mk P (mulSliceApply (KrasnerMNHyperring.hmul m) a s) := by
      intro s
      rw [mulSliceApply_def, mulSliceApply_def]
      have hinner : (fun r : Fin n ↦ (mk P ∘ a) ⟨s.val + r.val, by omega⟩) =
          mk P ∘ fun r : Fin n ↦ a ⟨s.val + r.val, by omega⟩ := rfl
      rw [hinner, hqg]
      have houter : (fun k : Fin n ↦
          if k.val < s.val then (mk P ∘ a) ⟨k.val, by omega⟩
          else if k.val = s.val then mk P (KrasnerMNHyperring.hmul m
            (fun r : Fin n ↦ a ⟨s.val + r.val, by omega⟩))
          else (mk P ∘ a) ⟨k.val + n - 1, by omega⟩) =
          mk P ∘ fun k : Fin n ↦
            if k.val < s.val then a ⟨k.val, by omega⟩
            else if k.val = s.val then KrasnerMNHyperring.hmul m
              (fun r : Fin n ↦ a ⟨s.val + r.val, by omega⟩)
            else a ⟨k.val + n - 1, by omega⟩ := by
        funext k; simp only [Function.comp_apply]; split_ifs <;> rfl
      rw [houter, hqg]
    change mulSliceApply qg x i = mulSliceApply qg x j
    rw [hx, hslice i, hslice j, KrasnerMNHyperring.hmul_assoc (m := m) a i j]
  hmul_hadd q i x := by
    choose a ha using fun k ↦ mk_surjective P (q k)
    choose b hb using fun j ↦ mk_surjective P (x j)
    have hq : q = mk P ∘ a := funext fun k ↦ (ha k).symm
    have hx : x = mk P ∘ b := funext fun j ↦ (hb j).symm
    let qf : (Fin m → QuotientHyperring P) → Set (QuotientHyperring P) :=
      fun s ↦ {z | ∃ c : Fin m → R, (∀ k, mk P (c k) = s k) ∧
        ∃ w ∈ CanonicalMAryHypergroup.hadd c, mk P w = z}
    let qg : (Fin n → QuotientHyperring P) → QuotientHyperring P :=
      fun s ↦ mk P (KrasnerMNHyperring.hmul m (fun k ↦ Classical.choose (mk_surjective P (s k))))
    have hqf : ∀ c : Fin m → R, qf (mk P ∘ c) = mk P '' CanonicalMAryHypergroup.hadd c :=
      fun c ↦ qHadd_mk_aux P c
    have hqg : ∀ c : Fin n → R, qg (mk P ∘ c) = mk P (KrasnerMNHyperring.hmul m c) :=
      fun c ↦ qHmul_mk_aux P c
    have hupd : ∀ u : R, Function.update (mk P ∘ a) i (mk P u) =
        mk P ∘ Function.update a i u := fun u ↦ by
      funext k
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki]
    change (fun y ↦ qg (Function.update q i y)) '' qf x =
      qf (fun j ↦ qg (Function.update q i (x j)))
    rw [hq, hx, hqf, ← Set.image_comp]
    have hlhs : ((fun y ↦ qg (Function.update (mk P ∘ a) i y)) ∘ mk P) =
        mk P ∘ fun u ↦ KrasnerMNHyperring.hmul m (Function.update a i u) := by
      funext u; simp only [Function.comp_apply, hupd, hqg]
    have hrhs : (fun j : Fin m ↦ qg (Function.update (mk P ∘ a) i ((mk P ∘ b) j))) =
        mk P ∘ fun j : Fin m ↦ KrasnerMNHyperring.hmul m (Function.update a i (b j)) := by
      funext j; simp only [Function.comp_apply, hupd, hqg]
    rw [hlhs, Set.image_comp, KrasnerMNHyperring.hmul_hadd (m := m) a i b, hrhs, hqf]
  hmul_zero q i h0 := by
    choose a ha using fun k ↦ mk_surjective P (q k)
    have hq : q = mk P ∘ a := funext fun k ↦ (ha k).symm
    change mk P (KrasnerMNHyperring.hmul m (fun k ↦ Classical.choose (mk_surjective P (q k)))) =
      mk P 0
    rw [hq]
    dsimp only [Function.comp_apply]
    rw [qHmul_mk_aux P a, mk_eq_iff]
    have hai : mk P (a i) = mk P 0 := by rwa [ha i]
    rcases mk_eq_iff.mp hai with ⟨p, hp, hap⟩
    rw [zero_binAdd, Set.mem_singleton_iff] at hap
    exact ⟨KrasnerMNHyperring.hmul m a, P.hmul_mem i (hap ▸ hp), by simp⟩
  hmul_comm q σ := by
    choose a ha using fun k ↦ mk_surjective P (q k)
    have hq : q = mk P ∘ a := funext fun k ↦ (ha k).symm
    change mk P (KrasnerMNHyperring.hmul m
        (fun k ↦ Classical.choose (mk_surjective P (q (σ k))))) =
      mk P (KrasnerMNHyperring.hmul m (fun k ↦ Classical.choose (mk_surjective P (q k))))
    rw [hq]
    dsimp only [Function.comp_apply]
    rw [qHmul_mk_aux P (a ∘ σ), qHmul_mk_aux P a, hmul_comm]
  hmul_one q := by
    rcases mk_surjective P q with ⟨a, rfl⟩
    have hpad : singlePad (m := n) (mk P 1) (mk P a) = mk P ∘ singlePad (m := n) (1 : R) a := by
      funext k; simp only [singlePad_apply, Function.comp_apply]; split_ifs <;> rfl
    change mk P (KrasnerMNHyperring.hmul m
        (fun k ↦ Classical.choose (mk_surjective P (singlePad (m := n) (mk P 1) (mk P a) k)))) =
      mk P a
    rw [hpad]
    dsimp only [Function.comp_apply]
    rw [qHmul_mk_aux P (singlePad (1 : R) a), hmul_one]

/-- The quotient $m$-ary hyperaddition on `mk P ∘ a` is the image of `hadd a`. -/
@[simp]
theorem hadd_mk (P : Hyperideal m n R) (a : Fin m → R) :
    CanonicalMAryHypergroup.hadd (mk P ∘ a) = mk P '' CanonicalMAryHypergroup.hadd a :=
  qHadd_mk_aux P a

/-- The quotient $n$-ary multiplication on `mk P ∘ b` is `mk P (hmul b)`. -/
@[simp]
theorem hmul_mk (P : Hyperideal m n R) (b : Fin n → R) :
    KrasnerMNHyperring.hmul m (mk P ∘ b) = mk P (KrasnerMNHyperring.hmul m b) :=
  qHmul_mk_aux P b

/-- The canonical projection `R → QuotientHyperring P` as a good unital homomorphism. -/
noncomputable def mkHom (P : Hyperideal m n R) : KrasnerMNHom m n R (QuotientHyperring P) where
  toFun := mk P
  map_hadd' a := (hadd_mk P a).symm
  map_hmul' b := (hmul_mk P b).symm
  map_zero' := rfl
  map_one' := rfl

/-- Applying `mkHom P` agrees with `mk P`. -/
@[simp]
theorem mkHom_apply (P : Hyperideal m n R) (r : R) : mkHom P r = mk P r := by rfl

/-- Surjectivity of the canonical projection homomorphism `mkHom P`. -/
theorem mkHom_surjective (P : Hyperideal m n R) : Function.Surjective (mkHom P) :=
  mk_surjective P

/-- An element maps to `0` under `mk P` if and only if it belongs to `P`. -/
@[simp]
theorem mk_eq_zero_iff {P : Hyperideal m n R} {r : R} : mk P r = 0 ↔ r ∈ P := by
  change mk P r = mk P 0 ↔ r ∈ P
  rw [mk_eq_iff]
  simp

/-- An element maps to `0` under `mkHom P` if and only if it belongs to `P`. -/
theorem mkHom_eq_zero_iff {P : Hyperideal m n R} {r : R} : mkHom P r = 0 ↔ r ∈ P := by
  rw [mkHom_apply, mk_eq_zero_iff]

/-- The kernel of `mkHom P` is `P`. -/
@[simp]
theorem ker_mkHom (P : Hyperideal m n R) : (mkHom P).ker = P := by
  ext r
  rw [KrasnerMNHom.mem_ker, mkHom_eq_zero_iff]

/-- The image of a hyperideal `I` of `R` in `QuotientHyperring P`. -/
noncomputable def mapIdeal (P I : Hyperideal m n R) : Hyperideal m n (QuotientHyperring P) :=
  (mkHom P).map (mkHom_surjective P) I

lemma mapIdeal_def (P I : Hyperideal m n R) :
    mapIdeal P I = (mkHom P).map (mkHom_surjective P) I := by rfl

/-- Monotonicity of `mapIdeal P`. -/
theorem mapIdeal_mono (P : Hyperideal m n R) {I₁ I₂ : Hyperideal m n R} (h : I₁ ≤ I₂) :
    mapIdeal P I₁ ≤ mapIdeal P I₂ :=
  (mkHom P).map_mono (mkHom_surjective P) h

/-- Elements of `I` map into `mapIdeal P I` under `mkHom P`. -/
theorem mkHom_mem_mapIdeal {P I : Hyperideal m n R} {r : R} (hr : r ∈ I) :
    mkHom P r ∈ mapIdeal P I :=
  KrasnerMNHom.mem_map.mpr ⟨r, hr, rfl⟩

/-- Pulling back `mapIdeal P I` along `mkHom P` recovers `I` whenever `P ≤ I`. -/
theorem comap_mapIdeal_of_le {P I : Hyperideal m n R} (hPI : P ≤ I) :
    (mkHom P).comap (mapIdeal P I) = I :=
  (mkHom P).comap_map_eq_of_ker_le (mkHom_surjective P) (by rwa [ker_mkHom])

/-- Membership in `mapIdeal P I` when `P ≤ I`. -/
theorem mem_mapIdeal_iff_of_le {P I : Hyperideal m n R} (hPI : P ≤ I) {r : R} :
    mkHom P r ∈ mapIdeal P I ↔ r ∈ I := by
  rw [← KrasnerMNHom.mem_comap, comap_mapIdeal_of_le hPI]

/-- For `P ≤ I`, `mapIdeal P I` is proper if and only if `I` is proper. -/
theorem mapIdeal_ne_top_iff_of_le {P I : Hyperideal m n R} (hPI : P ≤ I) :
    mapIdeal P I ≠ ⊤ ↔ I ≠ ⊤ := by
  rw [Hyperideal.ne_top_iff_one_not_mem, Hyperideal.ne_top_iff_one_not_mem,
    ← (mkHom P).map_one, mem_mapIdeal_iff_of_le hPI]

/-- For `P ≤ I`, the radical of `mapIdeal P I` equals `mapIdeal P I.radical`. -/
theorem radical_mapIdeal_of_le {P I : Hyperideal m n R} (hPI : P ≤ I) :
    (mapIdeal P I).radical = mapIdeal P I.radical :=
  ((mkHom P).map_radical_eq_of_ker_le (mkHom_surjective P) (by rwa [ker_mkHom])).symm

/-- The image of `P` itself in `QuotientHyperring P` is the zero hyperideal `⊥`. -/
@[simp]
theorem mapIdeal_self (P : Hyperideal m n R) : mapIdeal P P = ⊥ := by
  ext q
  rcases mkHom_surjective P q with ⟨r, rfl⟩
  rw [Hyperideal.mem_bot, mem_mapIdeal_iff_of_le le_rfl, mkHom_eq_zero_iff]

/-- Mapping the preimage of any hyperideal `J` of `QuotientHyperring P` recovers `J`. -/
theorem mapIdeal_comap (P : Hyperideal m n R) (J : Hyperideal m n (QuotientHyperring P)) :
    mapIdeal P ((mkHom P).comap J) = J := by
  ext q
  rcases mkHom_surjective P q with ⟨r, rfl⟩
  simp only [mapIdeal, KrasnerMNHom.mem_map, KrasnerMNHom.mem_comap]
  exact ⟨fun ⟨_, hx, heq⟩ ↦ heq ▸ hx, fun hr ↦ ⟨r, hr, rfl⟩⟩

/-- The preimage of any hyperideal of `QuotientHyperring P` contains `P`. -/
theorem le_comap_mkHom (P : Hyperideal m n R) (J : Hyperideal m n (QuotientHyperring P)) :
    P ≤ (mkHom P).comap J := by
  intro r hr
  rw [KrasnerMNHom.mem_comap, mkHom_eq_zero_iff.mpr hr]
  exact J.zero_mem

end QuotientStruct
end QuotientHyperring

/-! ### Section 3: Direct Products of Commutative Krasner $(m, n)$-Hyperrings -/

namespace Pi

section Product
open CanonicalMAryHypergroup CommKrasnerMNHyperring
variable {m n : ℕ} {ι : Type*} {R : ι → Type*} [∀ i, CommKrasnerMNHyperring m n (R i)]

/-- Coordinatewise commutative Krasner `(m, n)`-hyperring structure on a nonempty direct product
`∀ i, R i`. -/
instance instCommKrasnerMNHyperring [Nonempty ι] : CommKrasnerMNHyperring m n (∀ i, R i) where
  zero := fun _ ↦ 0
  neg := fun x i ↦ -(x i)
  one := fun _ ↦ 1
  two_le := CanonicalMAryHypergroup.two_le (m := m) (H := R (Classical.arbitrary ι))
  hadd x := {z | ∀ i, z i ∈ CanonicalMAryHypergroup.hadd (fun k ↦ x k i)}
  hadd_nonempty x := by
    choose z hz using fun i ↦ CanonicalMAryHypergroup.hadd_nonempty (fun k ↦ x k i)
    exact ⟨z, hz⟩
  hadd_comm x σ := by
    ext z
    exact forall_congr' fun i ↦ by
      have hc := CanonicalMAryHypergroup.hadd_comm (fun k ↦ x k i) σ
      exact Iff.of_eq (congrArg (z i ∈ ·) hc)
  hadd_assoc x i j := by
    have hslice : ∀ (s : Fin m) (z : ∀ t, R t),
        z ∈ sliceApply (fun y : Fin m → ∀ t, R t ↦
          {w | ∀ t, w t ∈ CanonicalMAryHypergroup.hadd (fun k ↦ y k t)}) x s ↔
        ∀ t, z t ∈ sliceApply CanonicalMAryHypergroup.hadd (fun k ↦ x k t) s := by
      intro s z
      rw [mem_sliceApply]
      constructor
      · rintro ⟨y, hy, hz⟩ t
        rw [mem_sliceApply]
        refine ⟨y t, hy t, ?_⟩
        convert hz t using 2
        funext k; dsimp only; split_ifs <;> rfl
      · intro h
        have hex : ∀ t,
            ∃ yt ∈ CanonicalMAryHypergroup.hadd (fun r : Fin m ↦ x ⟨s.val + r.val, by omega⟩ t),
            z t ∈ CanonicalMAryHypergroup.hadd (fun k : Fin m ↦
              if k.val < s.val then x ⟨k.val, by omega⟩ t
              else if k.val = s.val then yt
              else x ⟨k.val + m - 1, by omega⟩ t) := fun t ↦ mem_sliceApply.mp (h t)
        choose y hy hz using hex
        refine ⟨y, hy, fun t ↦ ?_⟩
        convert hz t using 2
        funext k; dsimp only; split_ifs <;> rfl
    ext z
    rw [hslice i, hslice j]
    exact forall_congr' fun t ↦
      Iff.of_eq (congrArg (z t ∈ ·) (CanonicalMAryHypergroup.hadd_assoc (fun k ↦ x k t) i j))
  hadd_zero a := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
    refine forall_congr' fun i ↦ ?_
    have hpad : (fun k : Fin m ↦ singlePad (0 : ∀ t, R t) a k i) = singlePad (0 : R i) (a i) := by
      funext k; simp only [singlePad_apply]; split_ifs <;> rfl
    rw [hpad, CanonicalMAryHypergroup.hadd_zero, Set.mem_singleton_iff]
  zero_mem_hadd_neg a := fun i ↦ by
    have hpad : (fun k : Fin m ↦ pairPad (0 : ∀ t, R t) a (fun t ↦ -(a t)) k i) =
        pairPad (0 : R i) (a i) (-(a i)) := by
      funext k; simp only [pairPad_apply]; split_ifs <;> rfl
    rw [hpad]
    exact CanonicalMAryHypergroup.zero_mem_hadd_neg (a i)
  neg_unique a b h := funext fun i ↦ by
    have hi := h i
    have hpad : (fun k : Fin m ↦ pairPad (0 : ∀ t, R t) a b k i) =
        pairPad (0 : R i) (a i) (b i) := by
      funext k; simp only [pairPad_apply]; split_ifs <;> rfl
    rw [hpad] at hi
    exact CanonicalMAryHypergroup.neg_unique (a i) (b i) hi
  hadd_rev a x i h := fun t ↦ by
    have hrev := CanonicalMAryHypergroup.hadd_rev (a t) (fun k ↦ x k t) i (h t)
    convert hrev using 2
    funext k
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  two_le_mul := KrasnerMNHyperring.two_le_mul (m := m) (n := n) (R := R (Classical.arbitrary ι))
  hmul a := fun i ↦ KrasnerMNHyperring.hmul m (fun k ↦ a k i)
  hmul_assoc x i j := funext fun t ↦ by
    have hslice : ∀ s : Fin n,
        mulSliceApply (fun a : Fin n → ∀ u, R u ↦
          fun u ↦ KrasnerMNHyperring.hmul m (fun k ↦ a k u)) x s t =
        mulSliceApply (KrasnerMNHyperring.hmul m) (fun k ↦ x k t) s := fun s ↦ by
      rw [mulSliceApply_def, mulSliceApply_def]
      congr 1; funext k; dsimp only; split_ifs <;> rfl
    rw [hslice i, hslice j, KrasnerMNHyperring.hmul_assoc (m := m) (fun k ↦ x k t) i j]
  hmul_hadd a i x := by
    have hupd : ∀ (u : ∀ t, R t) (t : ι),
        (fun k : Fin n ↦ Function.update a i u k t) =
          Function.update (fun k ↦ a k t) i (u t) := fun u t ↦ by
      funext k; by_cases hki : k = i <;> simp [hki]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩ t
      have hdist := KrasnerMNHyperring.hmul_hadd (m := m) (fun k ↦ a k t) i (fun j ↦ x j t)
      have hmem : KrasnerMNHyperring.hmul m (Function.update (fun k ↦ a k t) i (y t)) ∈
          CanonicalMAryHypergroup.hadd
            (fun j ↦ KrasnerMNHyperring.hmul m (Function.update (fun k ↦ a k t) i (x j t))) := by
        rw [← hdist]; exact ⟨y t, hy t, rfl⟩
      simpa only [hupd] using hmem
    · intro hz
      have hex : ∀ t, ∃ yt ∈ CanonicalMAryHypergroup.hadd (fun j ↦ x j t),
          KrasnerMNHyperring.hmul m (Function.update (fun k ↦ a k t) i yt) = z t := by
        intro t
        have hdist := KrasnerMNHyperring.hmul_hadd (m := m) (fun k ↦ a k t) i (fun j ↦ x j t)
        change z t ∈ (fun yt ↦ KrasnerMNHyperring.hmul m
            (Function.update (fun k ↦ a k t) i yt)) ''
            CanonicalMAryHypergroup.hadd (fun j ↦ x j t)
        rw [hdist]
        simpa only [hupd] using hz t
      choose y hy hzy using hex
      exact ⟨y, hy, funext fun t ↦ by simpa only [hupd] using hzy t⟩
  hmul_zero a i h0 := funext fun t ↦
    KrasnerMNHyperring.hmul_zero (m := m) (fun k ↦ a k t) i (congrFun h0 t)
  hmul_comm a σ := funext fun t ↦
    CommKrasnerMNHyperring.hmul_comm (m := m) (fun k ↦ a k t) σ
  hmul_one a := funext fun t ↦ by
    have hpad : (fun k : Fin n ↦ singlePad (1 : ∀ u, R u) a k t) =
        singlePad (1 : R t) (a t) := by
      funext k; simp only [singlePad_apply]; split_ifs <;> rfl
    rw [hpad, CommKrasnerMNHyperring.hmul_one]

/-- Membership in $m$-ary hyperaddition in a direct product is coordinatewise. -/
@[simp]
theorem mem_hadd [Nonempty ι] {x : Fin m → ∀ i, R i} {z : ∀ i, R i} :
    z ∈ CanonicalMAryHypergroup.hadd x ↔
      ∀ i, z i ∈ CanonicalMAryHypergroup.hadd (fun k ↦ x k i) := by rfl

/-- Evaluation of $n$-ary multiplication in a direct product is coordinatewise. -/
@[simp]
theorem hmul_apply [Nonempty ι] (a : Fin n → ∀ i, R i) (i : ι) :
    KrasnerMNHyperring.hmul m a i = KrasnerMNHyperring.hmul m (fun k ↦ a k i) := by rfl

/-- Membership in induced binary hyperaddition `binAdd` in a direct product is coordinatewise. -/
@[simp]
theorem binAdd_mem [Nonempty ι] {x y z : ∀ i, R i} :
    z ∈ binAdd (m := m) x y ↔ ∀ i, z i ∈ binAdd (m := m) (x i) (y i) := by
  rw [binAdd_def, mem_hadd]
  refine forall_congr' fun i ↦ ?_
  rw [binAdd_def]
  have hpad : (fun k : Fin m ↦ pairPad (0 : ∀ t, R t) x y k i) =
      pairPad (0 : R i) (x i) (y i) := by
    funext k; simp only [pairPad_apply]; split_ifs <;> rfl
  rw [hpad]

/-- Evaluation of induced binary multiplication `binMul` in a direct product is coordinatewise. -/
@[simp]
theorem binMul_apply [Nonempty ι] (x y : ∀ i, R i) (i : ι) :
    binMul (m := m) (n := n) x y i = binMul (m := m) (n := n) (x i) (y i) := by
  rw [binMul_def, binMul_def, hmul_apply]
  congr 1; funext k; simp only [pairPad_apply]; split_ifs <;> rfl

/-- Evaluation of binary powers `binPow` in a direct product is coordinatewise. -/
@[simp]
theorem binPow_apply [Nonempty ι] (x : ∀ i, R i) (t : ℕ) (i : ι) :
    binPow (m := m) (n := n) x t i = binPow (m := m) (n := n) (x i) t := by
  induction t with
  | zero => simp [binPow_zero]
  | succ t ih => simp [binPow_succ, ih]

/-- Evaluation of finite products `finsetProd` in a direct product is coordinatewise. -/
@[simp]
theorem finsetProd_apply [Nonempty ι] {κ : Type*} (s : Finset κ) (f : κ → ∀ i, R i) (i : ι) :
    finsetProd (m := m) (n := n) s f i =
      finsetProd (m := m) (n := n) s (fun k ↦ f k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finsetProd_empty]
  | @insert a s ha ih => simp [finsetProd_insert ha, ih]

/-- Evaluation of iterated $n$-ary products `gIter` in a direct product is coordinatewise. -/
@[simp]
theorem gIter_apply [Nonempty ι] (k : ℕ) (a : Fin (k * (n - 1) + 1) → ∀ i, R i) (i : ι) :
    gIter (m := m) (n := n) k a i = gIter (m := m) (n := n) k (fun j ↦ a j i) := by
  rw [gIter_eq_finsetProd, gIter_eq_finsetProd, finsetProd_apply]

end Product
end Pi

section PiHyperideal
variable {m n : ℕ} {ι : Type*} {R : ι → Type*} [∀ i, CommKrasnerMNHyperring m n (R i)]

/-- The product hyperideal `∏ i, Q i` inside the direct product `∀ i, R i`. -/
def piHyperideal [Nonempty ι] (Q : ∀ i, Hyperideal m n (R i)) : Hyperideal m n (∀ i, R i) where
  carrier := {x | ∀ i, x i ∈ Q i}
  zero_mem' := fun i ↦ (Q i).zero_mem
  neg_mem' hx := fun i ↦ (Q i).neg_mem (hx i)
  hadd_mem' hx _ hz := fun i ↦ (Q i).hadd_mem (fun k ↦ hx k i) (Pi.mem_hadd.mp hz i)
  hmul_mem' i hi := fun t ↦ by rw [Pi.hmul_apply]; exact (Q t).hmul_mem i (hi t)

/-- Membership in a product hyperideal is coordinatewise. -/
@[simp]
theorem mem_piHyperideal [Nonempty ι] {Q : ∀ i, Hyperideal m n (R i)} {x : ∀ i, R i} :
    x ∈ piHyperideal Q ↔ ∀ i, x i ∈ Q i := by rfl

/-- A product hyperideal is proper if and only if at least one coordinate hyperideal is proper. -/
theorem piHyperideal_ne_top_iff [Nonempty ι] {Q : ∀ i, Hyperideal m n (R i)} :
    piHyperideal Q ≠ ⊤ ↔ ∃ i, Q i ≠ ⊤ := by
  simp only [Hyperideal.ne_top_iff_one_not_mem, mem_piHyperideal]
  push Not
  rfl

/-- For a finite index set, the radical of a product hyperideal is the product of the radicals. -/
theorem radical_piHyperideal [Nonempty ι] [Finite ι] (Q : ∀ i, Hyperideal m n (R i)) :
    (piHyperideal Q).radical = piHyperideal (fun i ↦ (Q i).radical) := by
  ext x
  simp only [mem_piHyperideal, Hyperideal.mem_radical_iff_binPow, Pi.binPow_apply]
  constructor
  · rintro ⟨t, ht, h⟩ i
    exact ⟨t, ht, h i⟩
  · intro h
    classical
    let _ := Fintype.ofFinite ι
    have hfin : ∀ s : Finset ι,
        ∃ t : ℕ, 0 < t ∧ ∀ i ∈ s, binPow (m := m) (n := n) (x i) t ∈ Q i := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, Nat.one_pos, by simp⟩
      | @insert a s _ ih =>
        rcases ih with ⟨t₁, ht₁, h₁⟩
        rcases h a with ⟨t₂, ht₂, h₂⟩
        refine ⟨t₁ + t₂, by omega, fun i hi ↦ ?_⟩
        rw [CommKrasnerMNHyperring.binPow_add]
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact (Q i).binMul_mem_left _ h₂
        · exact (Q i).binMul_mem_right _ (h₁ i his)
    rcases hfin Finset.univ with ⟨t, ht, hmem⟩
    exact ⟨t, ht, fun i ↦ hmem i (Finset.mem_univ i)⟩

end PiHyperideal

end Hyperstructure
