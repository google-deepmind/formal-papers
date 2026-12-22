module

public import PaperLib.RepresentationTheory.FDRep.Frobenius
public import PaperLib.RepresentationTheory.FDRep.Semisimple
public import PaperLib.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal.Basic
public import PaperLib.RepresentationTheory.Modular.RegularTrace
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.Algebra.Algebra.CyclicQuotient
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RingTheory.Semisimple.RegularIsotypicComponent

import PaperLib.RepresentationTheory.Tensor.ProjectiveIdeal
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.Algebra.Module.Projective.Reduction.Basic
import TauCeti.Algebra.Module.Projective.Reduction.Lift
import TauCeti.Algebra.Module.Projective.Top
import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.Data.Matrix.Basis
import TauCeti.RepresentationTheory.GrothendieckGroup.FDRep
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RingTheory.Semisimple.Wedderburn.Blocks
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

/-!
# Brauer's Simple Counting Theorem, Projective Covers, and Tensor Summands

For a finite group $G$ and a field $k$, this module proves Serre's structural theorems in modular
representation theory (Serre, *Linear Representations of Finite Groups*, §§14.3–14.4, §15.5):

1. **Mod-commutator Freshman's dream and $p$-commutator radical** (`pCommRadical`): in char $p$,
   $(a + b)^p \equiv a^p + b^p \pmod{[A, A]}$, and $T_p(A) = \{x \mid \exists m,\, x^{p^m} \in
   [A, A]\}$ is a $k$-submodule containing $[A, A]$ and $J(A)$ (for semiprimary $A$).
2. **Matrix traces and split Artin–Wedderburn**: $[M_d(k), M_d(k)] = \ker(\mathrm{tr})$ and
   $\mathrm{tr}(M^{p^m}) = \mathrm{tr}(M)^{p^m}$, giving
   $\dim_k(A / T_p(A)) = |\mathrm{SimpleSubmoduleClasses}(A / J(A))|$ for alg. closed char-$p$ $k$.
3. **Group algebra $p$-regular classes and Brauer's counting theorem**: on $k[G]$,
   $[k[G], k[G]] = \ker(\mathrm{conjClassSumMap})$ and $T_p(k[G]) = \ker(\mathrm{pFreeClassMap})$.
4. **Projective covers and PIM–simple bijection**: unique projective covers in `FDRep k G`,
   `ProjIndecClasses k G ≃ TauCeti.SimpleClasses (FDRep k G)` via $P \mapsto P / J(k[G]) P$, and
   finiteness of both class types.
5. **Projective tensor summands (`projective_tensor_right`)**: projectives form a tensor ideal,
   every PIM $P'$ is a retract of $P \otimes X$ (and $X \otimes P$) for simple $X$ when $P \neq 0$
   is projective, and every subquotient $S$ of $V$ gives a retract $S \otimes P$ of $V \otimes P$.
6. **Concrete modular witness**: $S_3$ in char $2$ over `AlgebraicClosure (ZMod 2)` has $2$
   $2$-regular classes, $2$ simple classes, and $2$ PIM classes.

## References

* Nate Harman, Christopher Ryba, *A Tensor-Cube Version of the Saxl Conjecture*,
  arXiv:2206.13769 (2022) (source licensed under CC BY 4.0).
-/

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidAlgebra Pointwise

namespace RepresentationTheory.Modular
universe u v w
/-! ### Part 1: Jacobson's mod-commutator Freshman's dream and the `p`-commutator radical -/
private def FrobBox (α : Type*) := α
@[instance_reducible]
private def frobBoxAddCommGroup (α : Type*) [AddCommGroup α] : AddCommGroup (FrobBox α) :=
  inferInstanceAs (AddCommGroup α)
section ModCommutatorFreshman
variable {k : Type u} {A : Type v} [CommRing k] [Ring A] [Algebra k A]
private lemma list_prod_sub_rotate_mem (l : List A) (r : ℕ) :
    l.prod - (l.rotate r).prod ∈ TauCeti.commutatorSubmodule k A := by
  have h1 : ∀ t : List A, t.prod - (t.rotate 1).prod ∈ TauCeti.commutatorSubmodule k A
    | [] => by simp
    | x :: xs => by
      simp [List.rotate_cons_succ, List.rotate_zero, List.prod_cons, List.prod_append]
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := h1 (l.rotate r); rw [List.rotate_rotate] at hstep
    simpa [sub_add_sub_cancel] using Submodule.add_mem _ ih hstep
private def wordProd (a b : A) {n : ℕ} (f : Fin n → Bool) : A :=
  (List.ofFn fun i : Fin n ↦ if f i then a else b).prod
private lemma add_pow_eq_sum_wordProd (a b : A) :
    ∀ n : ℕ, (a + b) ^ n = ∑ f : Fin n → Bool, wordProd a b f
  | 0 => by rw [pow_zero, Fintype.sum_unique]; simp [wordProd]
  | n + 1 => by
    rw [pow_succ', add_pow_eq_sum_wordProd a b n, add_mul, Finset.mul_sum, Finset.mul_sum]
    let e : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun _ ↦ funext fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i }
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    have hcons (c : Bool) (f : Fin n → Bool) :
        wordProd a b (e (c, f)) = (if c then a else b) * wordProd a b f := by
      simp [wordProd, e, List.ofFn_succ, List.prod_cons]
    simp only [hcons, ↓reduceIte, Bool.false_eq_true]
private lemma mul_pow_sub_mul_pow_mem (x y : A) (n : ℕ) :
    (x * y) ^ (n + 1) - (y * x) ^ (n + 1) ∈ TauCeti.commutatorSubmodule k A := by
  have h2 : (y * x) ^ (n + 1) = (y * (x * y) ^ n) * x := by
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, pow_succ]; simp only [mul_assoc]
  rw [pow_succ', mul_assoc, h2]
  exact TauCeti.mul_sub_mul_mem_commutatorSubmodule k A x (y * (x * y) ^ n)

section CharPrime
variable {p : ℕ} [CharP k p] [Fact p.Prime]
/-- **Jacobson's mod-commutator Freshman's dream**: over a commutative ring `k` of prime
characteristic `p`, `(a + b) ^ p - (a ^ p + b ^ p) ∈ TauCeti.commutatorSubmodule k A`. -/
theorem add_pow_prime_sub_mem_commutatorSubmodule (a b : A) :
    (a + b) ^ p - (a ^ p + b ^ p) ∈ TauCeti.commutatorSubmodule k A := by
  classical
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  let Gp := Multiplicative (ZMod p)
  have hGp : Nat.card Gp = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  let instAct : MulAction Gp (ZMod p → Bool) :=
    { smul := fun g f x ↦ f (x + Multiplicative.toAdd g)
      one_smul := fun f ↦ funext fun x ↦ by change f (x + 0) = f x; rw [add_zero]
      mul_smul := fun g₁ g₂ f ↦ funext fun x ↦ by
        change f (x + (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂)) =
          f ((x + Multiplicative.toAdd g₁) + Multiplicative.toAdd g₂); rw [add_assoc] }
  let eFin : (ZMod p → Bool) ≃ (Fin p → Bool) := Equiv.arrowCongr
    { toFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩, invFun := fun i ↦ (i.val : ZMod p)
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt) } (Equiv.refl Bool)
  let W (f : ZMod p → Bool) : A := wordProd a b (eFin f)
  have hrot (g : Gp) (f : ZMod p → Bool) : W f - W (g • f) ∈ TauCeti.commutatorSubmodule k A := by
    let r : ℕ := (Multiplicative.toAdd g).val
    have hlist : (List.ofFn fun i : Fin p ↦ if eFin (g • f) i then a else b) =
        (List.ofFn fun i : Fin p ↦ if eFin f i then a else b).rotate r := by
      refine List.ext_getElem (by simp) fun j _ _ ↦ ?_
      simp only [List.getElem_ofFn, List.getElem_rotate, List.length_ofFn, eFin,
        Equiv.arrowCongr_apply, Equiv.coe_fn_symm_mk]
      have harg : ((j : ZMod p) + Multiplicative.toAdd g) = (((j + r) % p : ℕ) : ZMod p) := by
        rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
      change (if f ((j : ZMod p) + Multiplicative.toAdd g) then a else b) =
        if f (((j + r) % p : ℕ) : ZMod p) then a else b; rw [harg]
    change (List.ofFn _).prod - (List.ofFn _).prod ∈ _
    rw [hlist]; exact list_prod_sub_rotate_mem _ r
  let fT : ZMod p → Bool := fun _ ↦ true; let fF : ZMod p → Bool := fun _ ↦ false
  have hneTF : fT ≠ fF := fun h ↦ by simpa [fT, fF] using congrFun h (0 : ZMod p)
  let nonconst : Finset (ZMod p → Bool) := (Finset.univ.erase fT).erase fF
  have hdiff : (a + b) ^ p - (a ^ p + b ^ p) = ∑ f ∈ nonconst, W f := by
    apply sub_eq_of_eq_add'; rw [add_pow_eq_sum_wordProd a b p, ← eFin.sum_comp]
    rw [← Finset.add_sum_erase Finset.univ W (Finset.mem_univ fT),
      ← Finset.add_sum_erase (Finset.univ.erase fT) W
        (Finset.mem_erase.mpr ⟨hneTF.symm, Finset.mem_univ _⟩),
      show W fT = a ^ p by simp [W, wordProd, fT, eFin],
      show W fF = b ^ p by simp [W, wordProd, fF, eFin], add_assoc]
  rw [hdiff]
  let orb : (ZMod p → Bool) → Quotient (MulAction.orbitRel Gp (ZMod p → Bool)) := Quotient.mk _
  rw [← Finset.sum_fiberwise_of_maps_to (g := orb) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Submodule.sum_mem _ fun q _ ↦ ?_
  let fib := nonconst.filter (fun f ↦ orb f = q)
  change ∑ f ∈ fib, W f ∈ TauCeti.commutatorSubmodule k A
  by_cases hne : fib.Nonempty
  · obtain ⟨f₀, hf₀⟩ := hne; have ⟨hf₀_mem, hf₀_orb⟩ := Finset.mem_filter.mp hf₀
    have hstab : MulAction.stabilizer Gp f₀ = ⊥ := by
      have hdvd := Subgroup.card_subgroup_dvd_card (MulAction.stabilizer Gp f₀); rw [hGp] at hdvd
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hpcard
      · exact Subgroup.eq_bot_of_card_eq _ h1
      · exfalso; have htop := Subgroup.eq_top_of_card_eq _ (hpcard.trans hGp.symm)
        have hconst (x : ZMod p) : f₀ x = f₀ 0 := by
          have hx0 := congrFun (show Multiplicative.ofAdd x ∈ MulAction.stabilizer Gp f₀ by
            rw [htop]; trivial) (0 : ZMod p)
          change f₀ (0 + x) = f₀ 0 at hx0; rwa [zero_add] at hx0
        cases h0 : f₀ 0
        · exact (Finset.mem_erase.mp hf₀_mem).1 (funext fun x ↦ (hconst x).trans h0)
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hf₀_mem).2).1
            (funext fun x ↦ (hconst x).trans h0)
    have hfib_eq : (fib : Set (ZMod p → Bool)) = MulAction.orbit Gp f₀ := by
      ext f; simp only [Finset.mem_coe, fib, Finset.mem_filter, MulAction.mem_orbit_iff]
      refine ⟨fun ⟨_, hq⟩ ↦ Quotient.exact (hq.trans hf₀_orb.symm), fun ⟨g, hg⟩ ↦ ?_⟩; subst hg
      have hshift (c : Bool) (h : g • f₀ = fun _ ↦ c) : f₀ = fun _ ↦ c := funext fun x ↦ by
        have hx := congrFun h (x - Multiplicative.toAdd g)
        change f₀ (x - Multiplicative.toAdd g + Multiplicative.toAdd g) = c at hx
        rwa [sub_add_cancel] at hx
      refine ⟨Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hf₀_mem).1 (hshift false h),
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hf₀_mem).2).1
          (hshift true h), Finset.mem_univ _⟩⟩,
        (Quotient.sound (s := MulAction.orbitRel Gp (ZMod p → Bool)) ⟨g, rfl⟩).trans hf₀_orb⟩
    have hcard_fib : fib.card = p := by
      have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Gp f₀
      simp only [← Nat.card_eq_fintype_card] at hmul
      rw [hstab, Subgroup.card_bot, mul_one, hGp] at hmul
      rw [← Set.ncard_coe_finset fib, ← Nat.card_coe_set_eq, hfib_eq, hmul]
    have hsub : ∑ f ∈ fib, (W f - W f₀) ∈ TauCeti.commutatorSubmodule k A :=
      Submodule.sum_mem _ fun f hf ↦ by
        obtain ⟨g, rfl⟩ : f ∈ MulAction.orbit Gp f₀ := hfib_eq ▸ Finset.mem_coe.mpr hf
        simpa using TauCeti.neg_mem_commutatorSubmodule (hrot g f₀)
    have hzero : ∑ f ∈ fib, W f₀ = 0 := by
      rw [Finset.sum_const, hcard_fib, ← Nat.cast_smul_eq_nsmul k p (W f₀),
        CharP.cast_eq_zero, zero_smul]
    rwa [Finset.sum_sub_distrib, hzero, sub_zero] at hsub
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact Submodule.zero_mem _

/-- Closure of `TauCeti.commutatorSubmodule k A` under raising to the `p`-th power. -/
theorem pow_prime_mem_commutatorSubmodule {x : A} (hx : x ∈ TauCeti.commutatorSubmodule k A) :
    x ^ p ∈ TauCeti.commutatorSubmodule k A := by
  have hp : p.Prime := Fact.out; let Q := A ⧸ TauCeti.commutatorSubmodule k A
  let : AddCommGroup (FrobBox Q) := frobBoxAddCommGroup Q
  let : Module k (FrobBox Q) := Module.compHom Q
    { toFun := (· ^ p), map_one' := one_pow p, map_mul' := fun r s ↦ mul_pow r s p
      map_zero' := zero_pow hp.ne_zero, map_add' := fun r s ↦ add_pow_char r s p }
  let f : A →ₗ[k] FrobBox Q :=
    { toFun := fun a ↦ (Submodule.Quotient.mk (a ^ p) : Q)
      map_add' := fun a b ↦ by
        change (Submodule.Quotient.mk ((a + b) ^ p) : Q) = Submodule.Quotient.mk (a ^ p + b ^ p)
        rw [Submodule.Quotient.eq]; exact add_pow_prime_sub_mem_commutatorSubmodule (p := p) a b
      map_smul' := fun r a ↦ by
        dsimp only [RingHom.id_apply]
        change (Submodule.Quotient.mk ((r • a) ^ p) : Q) = (r ^ p) • Submodule.Quotient.mk (a ^ p)
        rw [smul_pow, Submodule.Quotient.mk_smul] }
  have hker : TauCeti.commutatorSubmodule k A ≤ LinearMap.ker f :=
    (TauCeti.commutatorSubmodule_le_ker_iff f).mpr fun u v ↦ by
      change (Submodule.Quotient.mk ((u * v) ^ p) : Q) = Submodule.Quotient.mk ((v * u) ^ p)
      rw [Submodule.Quotient.eq, ← Nat.sub_add_cancel hp.one_le]
      exact mul_pow_sub_mul_pow_mem u v (p - 1)
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp (hker hx))

/-- Closure of `TauCeti.commutatorSubmodule k A` under raising to any prime power `p ^ m`. -/
theorem pow_prime_pow_mem_commutatorSubmodule {x : A}
    (hx : x ∈ TauCeti.commutatorSubmodule k A) (m : ℕ) :
    x ^ (p ^ m) ∈ TauCeti.commutatorSubmodule k A := by
  induction m with
  | zero => simpa using hx
  | succ m ih => rw [pow_succ, pow_mul]; exact pow_prime_mem_commutatorSubmodule ih

private lemma pow_prime_pow_mem_of_le {x : A} {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (hx : x ^ (p ^ m₁) ∈ TauCeti.commutatorSubmodule k A) :
    x ^ (p ^ m₂) ∈ TauCeti.commutatorSubmodule k A := by
  rw [← Nat.add_sub_of_le h, pow_add, pow_mul]; exact pow_prime_pow_mem_commutatorSubmodule hx _

private lemma pow_prime_pow_eq_zero_of_pow_eq_zero {x : A} {N : ℕ} (h : x ^ N = 0) :
    x ^ (p ^ N) = 0 := by
  rw [← Nat.add_sub_of_le (Nat.lt_pow_self (n := N) (Fact.out : p.Prime).one_lt).le,
    pow_add, h, zero_mul]

/-- Iterated mod-commutator Freshman's dream for prime powers `p ^ m`. -/
theorem add_pow_prime_pow_sub_mem_commutatorSubmodule (a b : A) (m : ℕ) :
    (a + b) ^ (p ^ m) - (a ^ (p ^ m) + b ^ (p ^ m)) ∈ TauCeti.commutatorSubmodule k A := by
  have hsub (x y : A) (hxy : x - y ∈ TauCeti.commutatorSubmodule k A) :
      x ^ p - y ^ p ∈ TauCeti.commutatorSubmodule k A := by
    have h1 := add_pow_prime_sub_mem_commutatorSubmodule (k := k) (p := p) y (x - y)
    rw [add_sub_cancel] at h1
    rw [show x ^ p - y ^ p = (x ^ p - (y ^ p + (x - y) ^ p)) + (x - y) ^ p by abel]
    exact Submodule.add_mem _ h1 (pow_prime_mem_commutatorSubmodule (p := p) hxy)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (a + b) ^ (p ^ (m + 1)) - (a ^ (p ^ (m + 1)) + b ^ (p ^ (m + 1))) =
        (((a + b) ^ (p ^ m)) ^ p - (a ^ (p ^ m) + b ^ (p ^ m)) ^ p) +
          ((a ^ (p ^ m) + b ^ (p ^ m)) ^ p - ((a ^ (p ^ m)) ^ p + (b ^ (p ^ m)) ^ p)) by
      simp only [pow_succ, pow_mul]; abel]
    exact Submodule.add_mem _ (hsub _ _ ih)
      (add_pow_prime_sub_mem_commutatorSubmodule (k := k) (p := p) (a ^ (p ^ m)) (b ^ (p ^ m)))

/-- Mod-commutator Freshman's dream for finite sums and prime powers `p ^ m`. -/
theorem sum_pow_prime_pow_sub_mem_commutatorSubmodule {ι : Type*} (s : Finset ι)
    (f : ι → A) (m : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ m) - ∑ i ∈ s, (f i) ^ (p ^ m) ∈ TauCeti.commutatorSubmodule k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [show (f a + ∑ i ∈ s, f i) ^ (p ^ m) - (f a ^ (p ^ m) + ∑ i ∈ s, f i ^ (p ^ m)) =
        ((f a + ∑ i ∈ s, f i) ^ (p ^ m) - (f a ^ (p ^ m) + (∑ i ∈ s, f i) ^ (p ^ m))) +
          ((∑ i ∈ s, f i) ^ (p ^ m) - ∑ i ∈ s, f i ^ (p ^ m)) by abel]
    exact Submodule.add_mem _
      (add_pow_prime_pow_sub_mem_commutatorSubmodule (k := k) (p := p) (f a) (∑ i ∈ s, f i) m) ih
end CharPrime
end ModCommutatorFreshman

/-- The **$p$-commutator radical** $T_p(A) = \{x \in A \mid \exists m,\; x^{p^m} \in [A, A]\}$. -/
def pCommRadical (k : Type u) (p : ℕ) (A : Type v) [CommRing k] [CharP k p] [Fact p.Prime]
    [Ring A] [Algebra k A] : Submodule k A where
  carrier := {x : A | ∃ m : ℕ, x ^ (p ^ m) ∈ TauCeti.commutatorSubmodule k A}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨m₁, hx⟩ ⟨m₂, hy⟩; refine ⟨max m₁ m₂, ?_⟩
    simpa [sub_add_cancel] using Submodule.add_mem _
      (add_pow_prime_pow_sub_mem_commutatorSubmodule (k := k) (p := p) x y (max m₁ m₂))
      (Submodule.add_mem _ (pow_prime_pow_mem_of_le (le_max_left m₁ m₂) hx)
        (pow_prime_pow_mem_of_le (le_max_right m₁ m₂) hy))
  smul_mem' := fun r _ ⟨m, hx⟩ ↦ ⟨m, by rw [smul_pow]; exact Submodule.smul_mem _ _ hx⟩

section PCommRadicalAPI
variable {k : Type u} {p : ℕ} {A : Type v} [CommRing k] [CharP k p] [Fact p.Prime]
  [Ring A] [Algebra k A]

@[simp, grind =] theorem mem_pCommRadical_iff {x : A} :
    x ∈ pCommRadical k p A ↔ ∃ m : ℕ, x ^ (p ^ m) ∈ TauCeti.commutatorSubmodule k A := Iff.rfl

theorem commutatorSubmodule_le_pCommRadical :
    TauCeti.commutatorSubmodule k A ≤ pCommRadical k p A := fun _ hx ↦ ⟨0, by simpa using hx⟩

/-- Over a semiprimary `k`-algebra `A`, `Ring.jacobson A` lies in `pCommRadical k p A`. -/
theorem jacobson_le_pCommRadical [IsSemiprimaryRing A] :
    (Ring.jacobson A).restrictScalars k ≤ pCommRadical k p A := by
  intro x hx; obtain ⟨N, hN⟩ := IsSemiprimaryRing.isNilpotent (R := A)
  have hxN : x ^ N = 0 :=
    Ideal.mem_bot.mp (by rw [← Ideal.zero_eq_bot, ← hN]; exact Ideal.pow_mem_pow hx N)
  exact ⟨N, by rw [pow_prime_pow_eq_zero_of_pow_eq_zero (p := p) hxN]; exact zero_mem _⟩

/-- Pulling back `pCommRadical` along a surjective algebra map with nilpotent kernel. -/
theorem comap_pCommRadical_of_surjective_nilpotent_ker {B : Type w} [Ring B] [Algebra k B]
    (q : A →ₐ[k] B) (hq : Function.Surjective q)
    (hker : ∃ N : ℕ, ∀ y ∈ RingHom.ker q.toRingHom, y ^ N = 0) :
    (pCommRadical k p B).comap q.toLinearMap = pCommRadical k p A := by
  ext x; simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply, mem_pCommRadical_iff]
  refine ⟨fun ⟨m, hqm⟩ ↦ ?_, fun ⟨m, hxm⟩ ↦
    ⟨m, by rw [← map_pow]; exact TauCeti.map_mem_commutatorSubmodule q hxm⟩⟩
  have hmap_comm :
      (TauCeti.commutatorSubmodule k A).map q.toLinearMap = TauCeti.commutatorSubmodule k B := by
    refine le_antisymm
      (by rintro _ ⟨a, ha, rfl⟩; exact TauCeti.map_mem_commutatorSubmodule q ha) ?_
    rw [← Submodule.ker_mkQ ((TauCeti.commutatorSubmodule k A).map q.toLinearMap),
      TauCeti.commutatorSubmodule_le_ker_iff]
    intro b₁ b₂; obtain ⟨a₁, rfl⟩ := hq b₁; obtain ⟨a₂, rfl⟩ := hq b₂
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact ⟨a₁ * a₂ - a₂ * a₁, TauCeti.mul_sub_mul_mem_commutatorSubmodule k A a₁ a₂, by simp⟩
  rw [← hmap_comm] at hqm; obtain ⟨c, hc, hqc⟩ := hqm; obtain ⟨N, hN⟩ := hker
  have hyker : x ^ (p ^ m) - c ∈ RingHom.ker q.toRingHom := by
    rw [RingHom.mem_ker, map_sub, map_pow]; exact sub_eq_zero.mpr hqc.symm
  have hy0 : (x ^ (p ^ m) - c) ^ (p ^ N) = 0 :=
    pow_prime_pow_eq_zero_of_pow_eq_zero (p := p) (hN _ hyker)
  refine ⟨m + N, ?_⟩
  have hdiff := add_pow_prime_pow_sub_mem_commutatorSubmodule (k := k) (p := p)
    c (x ^ (p ^ m) - c) N
  rw [add_sub_cancel, hy0, add_zero, ← pow_mul, ← pow_add] at hdiff
  simpa [sub_add_cancel] using Submodule.add_mem _ hdiff
    (pow_prime_pow_mem_commutatorSubmodule hc N)

/-- Surjective algebra maps with nilpotent kernel induce equivalences on `A ⧸ pCommRadical`. -/
noncomputable def quotientPCommRadicalEquivOfSurjective {B : Type w} [Ring B] [Algebra k B]
    (q : A →ₐ[k] B) (hq : Function.Surjective q)
    (hker : ∃ N : ℕ, ∀ y ∈ RingHom.ker q.toRingHom, y ^ N = 0) :
    (A ⧸ pCommRadical k p A) ≃ₗ[k] (B ⧸ pCommRadical k p B) := by
  have hcomap := comap_pCommRadical_of_surjective_nilpotent_ker (k := k) (p := p) q hq hker
  refine LinearEquiv.ofBijective
    (Submodule.mapQ (pCommRadical k p A) (pCommRadical k p B) q.toLinearMap hcomap.ge) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, hcomap, Submodule.mkQ_map_self]
  · rw [← LinearMap.range_eq_top, Submodule.range_mapQ, LinearMap.range_eq_top.mpr hq,
      Submodule.map_top, Submodule.range_mkQ]
end PCommRadicalAPI

/-! ### Part 2: Matrix commutators, trace of prime powers, and split Artin–Wedderburn dimension -/
/-- Over any commutative ring `k`, `[M_d(k), M_d(k)] = ker(trace)`. -/
theorem commutatorSubmodule_matrix_eq_ker_trace {k : Type u} [CommRing k] (d : ℕ) :
    TauCeti.commutatorSubmodule k (Matrix (Fin d) (Fin d) k) =
      LinearMap.ker (Matrix.traceLinearMap (Fin d) k k) := by
  refine le_antisymm ((TauCeti.commutatorSubmodule_le_ker_iff _).mpr fun X Y ↦
    Matrix.trace_mul_comm X Y) fun M hM ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim M 0]; exact Submodule.zero_mem _
  · let i₀ : Fin d := ⟨0, hd⟩
    have hoff (i j : Fin d) (hij : i ≠ j) :
        Matrix.single i j (1 : k) ∈ TauCeti.commutatorSubmodule k (Matrix (Fin d) (Fin d) k) := by
      simpa [Matrix.single_mul_single_eq_ite, hij.symm] using
        TauCeti.mul_sub_mul_mem_commutatorSubmodule k (Matrix (Fin d) (Fin d) k)
          (Matrix.single i i (1 : k)) (Matrix.single i j (1 : k))
    have hdiag (i : Fin d) : Matrix.single i i (1 : k) - Matrix.single i₀ i₀ (1 : k) ∈
        TauCeti.commutatorSubmodule k (Matrix (Fin d) (Fin d) k) := by
      simpa [Matrix.single_mul_single_eq_ite] using
        TauCeti.mul_sub_mul_mem_commutatorSubmodule k (Matrix (Fin d) (Fin d) k)
          (Matrix.single i i₀ (1 : k)) (Matrix.single i₀ i (1 : k))
    have htr : ∑ i : Fin d, M i i = 0 := LinearMap.mem_ker.mp hM
    have hdecomp : M = (∑ i : Fin d, M i i • (Matrix.single i i (1 : k) - Matrix.single i₀ i₀ 1)) +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, M i j • Matrix.single i j 1 := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single M]
      have hsub : ∑ i : Fin d, M i i • Matrix.single i₀ i₀ (1 : k) = 0 := by
        rw [← Finset.sum_smul, htr, zero_smul]
      simp_rw [smul_sub, Finset.sum_sub_distrib, hsub, sub_zero]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Matrix.smul_single, smul_eq_mul, mul_one]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hdiag i))
      (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j hj ↦
        Submodule.smul_mem _ _ (hoff i j (Finset.ne_of_mem_erase hj).symm))

/-- In prime characteristic `p`, `(M ^ (p ^ m)).trace = M.trace ^ (p ^ m)`. -/
theorem trace_pow_prime_pow {k : Type u} {p : ℕ} [CommRing k] [CharP k p] [Fact p.Prime]
    {d : ℕ} (M : Matrix (Fin d) (Fin d) k) (m : ℕ) :
    (M ^ (p ^ m)).trace = M.trace ^ (p ^ m) := by
  have hp : p.Prime := Fact.out
  have hstep (X : Matrix (Fin d) (Fin d) k) : (X ^ p).trace = X.trace ^ p := by
    have hX : X = ∑ x : Fin d × Fin d, X x.1 x.2 • Matrix.single x.1 x.2 (1 : k) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
    have hmem := sum_pow_prime_pow_sub_mem_commutatorSubmodule (k := k) (p := p)
      (Finset.univ : Finset (Fin d × Fin d))
      (fun x ↦ X x.1 x.2 • Matrix.single x.1 x.2 (1 : k)) 1
    rw [pow_one, ← hX] at hmem
    have htr0 : (X ^ p - ∑ x : Fin d × Fin d,
        (X x.1 x.2 • Matrix.single x.1 x.2 (1 : k)) ^ p).trace = 0 :=
      (commutatorSubmodule_matrix_eq_ker_trace (k := k) d).le hmem
    rw [Matrix.trace_sub, Matrix.trace_sum, sub_eq_zero, Fintype.sum_prod_type] at htr0; rw [htr0]
    have hterm (i j : Fin d) :
        ((X i j • Matrix.single i j (1 : k)) ^ p).trace = if i = j then (X i i) ^ p else 0 := by
      rw [smul_pow, Matrix.trace_smul, smul_eq_mul]
      by_cases hij : i = j
      · subst hij
        have hpow_diag : (Matrix.single i i (1 : k)) ^ p = Matrix.single i i (1 : k) := by
          rw [← Nat.sub_add_cancel hp.one_le]
          induction p - 1 with
          | zero => simp
          | succ q ih => rw [pow_succ, ih, Matrix.single_mul_single_same, mul_one]
        simp [hpow_diag]
      · have hsq : (Matrix.single i j (1 : k)) ^ 2 = 0 := by
          rw [sq, Matrix.single_mul_single_eq_ite]; simp [Ne.symm hij]
        have hpow_off : (Matrix.single i j (1 : k)) ^ p = 0 := by
          rw [← Nat.add_sub_of_le hp.two_le, pow_add, hsq, zero_mul]
        simp [hpow_off, hij]
    simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change ∑ i : Fin d, X i i ^ p = (∑ i : Fin d, X i i) ^ p; rw [sum_pow_char]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, hstep, ih, ← pow_mul, ← pow_succ]

private lemma commutatorSubmodule_pi_matrix_eq_ker {k : Type u} [CommRing k]
    {n : ℕ} (d : Fin n → ℕ) :
    TauCeti.commutatorSubmodule k (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) k) =
      LinearMap.ker (LinearMap.pi fun i : Fin n ↦
        (Matrix.traceLinearMap (Fin (d i)) k k).comp (LinearMap.proj i)) := by
  refine le_antisymm ((TauCeti.commutatorSubmodule_le_ker_iff _).mpr fun x y ↦
    funext fun i ↦ Matrix.trace_mul_comm (x i) (y i)) fun x hx ↦ ?_
  rw [(Finset.univ_sum_single x).symm]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hxi : x i ∈ TauCeti.commutatorSubmodule k (Matrix (Fin (d i)) (Fin (d i)) k) := by
    rw [commutatorSubmodule_matrix_eq_ker_trace]; exact congrFun (LinearMap.mem_ker.mp hx) i
  let emb : Matrix (Fin (d i)) (Fin (d i)) k →ₙₐ[k]
      (∀ j : Fin n, Matrix (Fin (d j)) (Fin (d j)) k) :=
    { toFun := Pi.single (M := fun j : Fin n ↦ Matrix (Fin (d j)) (Fin (d j)) k) i
      map_smul' := fun r M ↦ by simp [Pi.single_smul], map_zero' := Pi.single_zero i
      map_add' := fun M N ↦ funext fun j ↦
        if hj : j = i then by subst hj; simp else by simp [hj]
      map_mul' := fun M N ↦ funext fun j ↦
        if hj : j = i then by subst hj; simp else by simp [hj] }
  exact TauCeti.map_mem_commutatorSubmodule emb hxi

/-- Over an algebraically closed field `k` of prime characteristic `p`, `finrank k (A ⧸ T_p(A))`
equals the number of simple module classes of `A ⧸ Ring.jacobson A`. -/
theorem finrank_quotient_pCommRadical_eq_card_simpleSubmoduleClasses
    {k : Type u} {A : Type v} {p : ℕ} [Field k] [IsAlgClosed k] [CharP k p] [Fact p.Prime]
    [Ring A] [Algebra k A] [FiniteDimensional k A] :
    Module.finrank k (A ⧸ pCommRadical k p A) =
      Nat.card (TauCeti.SimpleSubmoduleClasses (A ⧸ Ring.jacobson A) (A ⧸ Ring.jacobson A)) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : IsSemiprimaryRing A := inferInstance
  let q : A →ₐ[k] A ⧸ Ring.jacobson A := Ideal.Quotient.mkₐ k (Ring.jacobson A)
  have hq : Function.Surjective q := Ideal.Quotient.mkₐ_surjective k (Ring.jacobson A)
  have : FiniteDimensional k (A ⧸ Ring.jacobson A) := Module.Finite.of_surjective q.toLinearMap hq
  have hker : ∃ N : ℕ, ∀ y ∈ RingHom.ker q.toRingHom, y ^ N = 0 := by
    obtain ⟨N, hN⟩ := IsSemiprimaryRing.isNilpotent (R := A)
    exact ⟨N, fun y hy ↦ Ideal.mem_bot.mp (by
      rw [← Ideal.zero_eq_bot, ← hN]
      exact Ideal.pow_mem_pow (by simpa [q] using hy) N)⟩
  let e1 := quotientPCommRadicalEquivOfSurjective (k := k) (p := p) q hq hker
  let W := IsSemisimpleRing.splitWedderburnAlgebraPresentation k (A ⧸ Ring.jacobson A)
  let B := ∀ i : Fin W.blockCount, Matrix (Fin (W.degree i)) (Fin (W.degree i)) k
  let e2 := quotientPCommRadicalEquivOfSurjective (k := k) (p := p)
    W.equiv.toAlgHom W.equiv.surjective
    ⟨1, fun y hy ↦ by rw [pow_one]; exact W.equiv.injective (by simpa using hy)⟩
  let trMap : B →ₗ[k] (Fin W.blockCount → k) :=
    LinearMap.pi fun i ↦ (Matrix.traceLinearMap (Fin (W.degree i)) k k).comp (LinearMap.proj i)
  have hker_tr : LinearMap.ker trMap = pCommRadical k p B := by
    ext x; rw [mem_pCommRadical_iff, LinearMap.mem_ker]
    refine ⟨fun hx ↦ ⟨0, by rw [pow_zero, pow_one, commutatorSubmodule_pi_matrix_eq_ker]; exact hx⟩,
      fun ⟨m, hxm⟩ ↦ ?_⟩
    rw [commutatorSubmodule_pi_matrix_eq_ker, LinearMap.mem_ker] at hxm
    ext i; have hi : ((x i) ^ (p ^ m)).trace = 0 := congrFun hxm i
    rw [trace_pow_prime_pow] at hi; exact eq_zero_of_pow_eq_zero hi
  have hsurj_tr : Function.Surjective trMap := fun f ↦
    ⟨fun i ↦ Matrix.single ⟨0, NeZero.pos (W.degree i)⟩ ⟨0, NeZero.pos (W.degree i)⟩ (f i),
      funext fun i ↦ Matrix.trace_single_eq_same
        (⟨0, NeZero.pos (W.degree i)⟩ : Fin (W.degree i)) (f i)⟩
  let e3 : (B ⧸ pCommRadical k p B) ≃ₗ[k] (Fin W.blockCount → k) :=
    (Submodule.quotEquivOfEq _ _ hker_tr.symm).trans (trMap.quotKerEquivOfSurjective hsurj_tr)
  have : ∀ i : Fin W.blockCount, Nonempty (Fin (W.degree i)) :=
    fun i ↦ ⟨⟨0, NeZero.pos (W.degree i)⟩⟩
  rw [(e1.trans (e2.trans e3)).finrank_eq, Module.finrank_fin_fun]
  simpa [Nat.card_fin] using W.equiv.toRingEquiv.card_simpleSubmoduleClasses_eq_of_pi.symm

/-! ### Part 3: $p$-regular conjugacy classes and the group-algebra $p$-commutator quotient -/
/-- A conjugacy class is **$p$-regular** if every element is `MonoidAlgebra.IsPRegularElem p`. -/
def IsPRegularConjClass {G : Type v} [Group G] (p : ℕ) (c : ConjClasses G) : Prop :=
  ∀ g ∈ c.carrier, MonoidAlgebra.IsPRegularElem p g

@[simp, grind =] theorem isPRegularConjClass_mk_iff {G : Type v} [Group G] (p : ℕ) (g : G) :
    IsPRegularConjClass p (ConjClasses.mk g) ↔ MonoidAlgebra.IsPRegularElem p g := by
  refine ⟨fun h ↦ h g (ConjClasses.mem_carrier_iff_mk_eq.mpr rfl), fun hg h hh ↦ ?_⟩
  obtain ⟨u, rfl⟩ := isConj_iff.mp
    (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hh).symm)
  exact hg.conj u

/-- For prime `p` and finite `G`, a class is $p$-regular iff no element has order divisible
by `p`. -/
theorem isPRegularConjClass_iff_not_dvd_orderOf {G : Type v} [Group G] [Finite G] (p : ℕ)
    [Fact p.Prime] (c : ConjClasses G) :
    IsPRegularConjClass p c ↔ ∀ g ∈ c.carrier, ¬ p ∣ orderOf g :=
  forall₂_congr fun g _ ↦ by
    rw [MonoidAlgebra.isPRegularElem_of_prime_iff Fact.out g]
    exact and_iff_right (isOfFinOrder_of_finite g)

/-- The type of $p$-regular conjugacy classes of a group `G`. -/
abbrev PRegularConjClasses (p : ℕ) (G : Type v) [Group G] :=
  {c : ConjClasses G // IsPRegularConjClass p c}

private lemma single_eq_smul_basis {k : Type u} {G : Type v} [CommRing k] [Group G] (g : G)
    (r : k) : MonoidAlgebra.single g r = r • (MonoidAlgebra.basis G k g) := by
  rw [MonoidAlgebra.basis_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

section ConjClassSum
variable (k : Type u) (G : Type v) [CommRing k] [Group G]
/-- The `k`-linear map sending `x : k[G]` to its class-sum function on `ConjClasses G`. -/
noncomputable def conjClassSumMap : MonoidAlgebra k G →ₗ[k] (ConjClasses G → k) := by
  classical
  exact (MonoidAlgebra.basis G k).constr k fun g : G ↦ Pi.single (ConjClasses.mk g) (1 : k)
variable {k G}
@[simp, grind =] theorem conjClassSumMap_single_mk (g : G) (r : k) :
    conjClassSumMap k G (MonoidAlgebra.single g r) (ConjClasses.mk g) = r := by
  classical
  rw [single_eq_smul_basis, map_smul, conjClassSumMap, Module.Basis.constr_basis]; simp

theorem conjClassSumMap_single_of_ne {g : G} {c : ConjClasses G} (h : ConjClasses.mk g ≠ c)
    (r : k) : conjClassSumMap k G (MonoidAlgebra.single g r) c = 0 := by
  classical
  rw [single_eq_smul_basis, map_smul, conjClassSumMap, Module.Basis.constr_basis]; simp [h.symm]

/-- The kernel of `conjClassSumMap k G` equals `TauCeti.commutatorSubmodule k k[G]`. -/
theorem ker_conjClassSumMap :
    LinearMap.ker (conjClassSumMap k G) = TauCeti.commutatorSubmodule k k[G] := by
  classical
  refine le_antisymm ?_ ?_
  · intro x hx
    have hconj_diff {g h : G} (hgh : ConjClasses.mk g = ConjClasses.mk h) :
        MonoidAlgebra.single g (1 : k) - MonoidAlgebra.single h (1 : k) ∈
          TauCeti.commutatorSubmodule k k[G] := by
      obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hgh)
      have hcomm := TauCeti.mul_sub_mul_mem_commutatorSubmodule k k[G]
        (MonoidAlgebra.single (u * g) (1 : k)) (MonoidAlgebra.single u⁻¹ (1 : k))
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one,
        hu, inv_mul_cancel_left] at hcomm
      simpa using TauCeti.neg_mem_commutatorSubmodule hcomm
    choose rep hrep using ConjClasses.exists_rep (α := G)
    have hsum_zero : ∑ g ∈ x.coeff.support,
        x.coeff g • MonoidAlgebra.single (rep (ConjClasses.mk g)) (1 : k) = 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk)
        (t := x.coeff.support.image ConjClasses.mk) (fun g hg ↦ Finset.mem_image_of_mem _ hg)]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2], ← Finset.sum_smul]
      have hcoeff : ∑ g ∈ x.coeff.support.filter (fun g ↦ ConjClasses.mk g = c), x.coeff g = 0 := by
        have h0 : conjClassSumMap k G x c = 0 := congrFun (LinearMap.mem_ker.mp hx) c
        rw [← x.sum_coeff_single, Finsupp.sum, map_sum, Finset.sum_apply] at h0
        rw [Finset.sum_congr rfl fun g _ ↦ show
            conjClassSumMap k G (MonoidAlgebra.single g (x.coeff g)) c =
              if ConjClasses.mk g = c then x.coeff g else 0 by
            by_cases hc : ConjClasses.mk g = c
            · subst hc; simp
            · simp [conjClassSumMap_single_of_ne hc, hc]] at h0
        rwa [Finset.sum_filter]
      rw [hcoeff, zero_smul]
    have hdecomp : x = ∑ g ∈ x.coeff.support, x.coeff g •
        (MonoidAlgebra.single g (1 : k) - MonoidAlgebra.single (rep (ConjClasses.mk g)) 1) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, hsum_zero, sub_zero]
      conv_lhs => rw [← x.sum_coeff_single, Finsupp.sum]
      exact Finset.sum_congr rfl fun g _ ↦ by rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun g _ ↦
      Submodule.smul_mem _ (x.coeff g) (hconj_diff (hrep (ConjClasses.mk g)).symm)
  · refine (TauCeti.commutatorSubmodule_le_ker_iff _).mpr fun x y ↦ ?_
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp [add_mul, mul_add, ih₁, ih₂]
    | single g r =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ ih₁ ih₂ => simp [mul_add, add_mul, ih₁, ih₂]
      | single h s =>
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_comm r s]
        have hconj : ConjClasses.mk (g * h) = ConjClasses.mk (h * g) :=
          ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, by group⟩)
        ext c; by_cases hc : ConjClasses.mk (g * h) = c
        · rw [← hc, conjClassSumMap_single_mk, hconj, conjClassSumMap_single_mk]
        · rw [conjClassSumMap_single_of_ne hc, conjClassSumMap_single_of_ne (hconj ▸ hc)]
end ConjClassSum

/-- The `p`-regular conjugacy class of the `p`-free part of `g`. -/
noncomputable def pFreeClass (p : ℕ) [Fact p.Prime] {G : Type v} [Group G] [Finite G] (g : G) :
    PRegularConjClasses p G :=
  ⟨ConjClasses.mk (TauCeti.pFreePart p g), (isPRegularConjClass_mk_iff p _).mpr <|
    Or.inr ⟨isOfFinOrder_of_finite _, TauCeti.not_dvd_orderOf_pFreePart Fact.out
      (orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)).ne'⟩⟩

/-- Projection `k[G] →ₗ[k] (PRegularConjClasses p G → k)` summing coefficients by `pFreeClass`. -/
noncomputable def pFreeClassMap (k : Type u) (p : ℕ) (G : Type v) [CommRing k]
    [Fact p.Prime] [Group G] [Finite G] :
    MonoidAlgebra k G →ₗ[k] (PRegularConjClasses p G → k) := by
  classical
  exact (MonoidAlgebra.basis G k).constr k fun g : G ↦ Pi.single (pFreeClass p g) (1 : k)

section GroupAlgebraPrimeFinite
variable {k : Type u} {p : ℕ} {G : Type v} [CommRing k] [Fact p.Prime] [Group G] [Finite G]

private lemma pFreeClass_of_mk_eq {d : PRegularConjClasses p G} {s : G}
    (hs : ConjClasses.mk s = d.val) : pFreeClass p s = d := by
  have hreg : MonoidAlgebra.IsPRegularElem p s :=
    (isPRegularConjClass_mk_iff p s).mp (hs ▸ d.property)
  have hself : TauCeti.pFreePart p s = s :=
    (TauCeti.eq_pFreePart Fact.out (Commute.one_right s) (mul_one s)
      ((MonoidAlgebra.isPRegularElem_of_prime_iff Fact.out s).mp hreg).2
      (show orderOf (1 : G) = p ^ 0 by simp)).symm
  exact Subtype.ext <| by change ConjClasses.mk (TauCeti.pFreePart p s) = d.val; rw [hself, hs]

omit [Fact p.Prime] in
private lemma pFreeClass_pow_eq {g : G} {m : ℕ} (hm : (Nat.card G).factorization p ≤ m) :
    g ^ (p ^ m) = (TauCeti.pFreePart p g) ^ (p ^ m) := by
  have hg0 : orderOf g ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)).ne'
  have hle : (orderOf g).factorization p ≤ m :=
    ((Nat.factorization_le_iff_dvd hg0 Nat.card_pos.ne').mpr (orderOf_dvd_natCard g) p).trans hm
  have hu : (TauCeti.pPart p g) ^ (p ^ m) = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (by rw [TauCeti.orderOf_pPart p g]; exact pow_dvd_pow p hle)
  conv_lhs => rw [← TauCeti.pFreePart_mul_pPart p g]
  rw [(TauCeti.commute_pFreePart_pPart p g).mul_pow, hu, mul_one]

private lemma isConj_of_pow_prime_pow_isConj {s₁ s₂ : G}
    (hs₁ : MonoidAlgebra.IsPRegularElem p s₁) (hs₂ : MonoidAlgebra.IsPRegularElem p s₂)
    {m : ℕ} (h : IsConj (s₁ ^ (p ^ m)) (s₂ ^ (p ^ m))) : IsConj s₁ s₂ := by
  have hp : p.Prime := Fact.out; let N := orderOf s₁ * orderOf s₂
  have hNpos : 0 < N := Nat.mul_pos (orderOf_pos_iff.mpr (isOfFinOrder_of_finite s₁))
    (orderOf_pos_iff.mpr (isOfFinOrder_of_finite s₂))
  have hcop : Nat.Coprime (p ^ m) N := Nat.Coprime.pow_left m <|
    hp.coprime_iff_not_dvd.mpr fun hd ↦ (hp.dvd_mul.mp hd).elim
      ((MonoidAlgebra.isPRegularElem_of_prime_iff hp s₁).mp hs₁).2
      ((MonoidAlgebra.isPRegularElem_of_prime_iff hp s₂).mp hs₂).2
  let a : ℕ := (p ^ m) ^ (N.totient - 1)
  have hmod : p ^ m * a ≡ 1 [MOD N] := by
    have ht := Nat.ModEq.pow_totient hcop
    rwa [← Nat.add_sub_of_le (Nat.totient_pos.mpr hNpos), pow_add, pow_one] at ht
  have hpos : 1 ≤ p ^ m * a := Nat.mul_pos (pow_pos hp.pos m) (pow_pos (pow_pos hp.pos m) _)
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hpos).mp hmod.symm
  have hdiv : p ^ m * a = N * q + 1 := by omega
  have hpow1 : (s₁ ^ (p ^ m)) ^ a = s₁ := by
    rw [← pow_mul, hdiv, pow_add, pow_one, mul_assoc, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
  have hpow2 : (s₂ ^ (p ^ m)) ^ a = s₂ := by
    rw [← pow_mul, hdiv, pow_add, pow_one]; dsimp only [N]
    rw [mul_comm (orderOf s₁), mul_assoc, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
  obtain ⟨u, hu⟩ := isConj_iff.mp h; refine isConj_iff.mpr ⟨u, ?_⟩
  have hpow := congrArg (· ^ a) hu; rwa [conj_pow, hpow1, hpow2] at hpow

private lemma mk_pow_prime_pow_eq_iff {g₁ g₂ : G} {m : ℕ}
    (hm : (Nat.card G).factorization p ≤ m) :
    ConjClasses.mk (g₁ ^ (p ^ m)) = ConjClasses.mk (g₂ ^ (p ^ m)) ↔
      pFreeClass p g₁ = pFreeClass p g₂ := by
  rw [Subtype.ext_iff]; change ConjClasses.mk (g₁ ^ (p ^ m)) = ConjClasses.mk (g₂ ^ (p ^ m)) ↔
    ConjClasses.mk (TauCeti.pFreePart p g₁) = ConjClasses.mk (TauCeti.pFreePart p g₂)
  rw [pFreeClass_pow_eq (g := g₁) hm, pFreeClass_pow_eq (g := g₂) hm,
    ConjClasses.mk_eq_mk_iff_isConj, ConjClasses.mk_eq_mk_iff_isConj]
  exact ⟨fun h ↦ isConj_of_pow_prime_pow_isConj
      ((isPRegularConjClass_mk_iff p _).mp (pFreeClass p g₁).property)
      ((isPRegularConjClass_mk_iff p _).mp (pFreeClass p g₂).property) h,
    fun h ↦ let ⟨u, hu⟩ := isConj_iff.mp h; isConj_iff.mpr ⟨u, by rw [← conj_pow, hu]⟩⟩

@[simp, grind =] theorem pFreeClassMap_single_self (g : G) (r : k) :
    pFreeClassMap k p G (MonoidAlgebra.single g r) (pFreeClass p g) = r := by
  classical
  rw [single_eq_smul_basis, map_smul, pFreeClassMap, Module.Basis.constr_basis]; simp
theorem pFreeClassMap_single_of_ne {g : G} {d : PRegularConjClasses p G} (h : pFreeClass p g ≠ d)
    (r : k) : pFreeClassMap k p G (MonoidAlgebra.single g r) d = 0 := by
  classical
  rw [single_eq_smul_basis, map_smul, pFreeClassMap, Module.Basis.constr_basis]; simp [h.symm]

/-- `pFreeClassMap k p G` is surjective onto `PRegularConjClasses p G → k`. -/
theorem pFreeClassMap_surjective : Function.Surjective (pFreeClassMap k p G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (PRegularConjClasses p G) := Fintype.ofFinite _
  intro f; choose rep hrep using fun c : PRegularConjClasses p G ↦ ConjClasses.exists_rep c.val
  refine ⟨∑ c : PRegularConjClasses p G, MonoidAlgebra.single (rep c) (f c), funext fun d ↦ ?_⟩
  rw [map_sum, Finset.sum_apply]
  have hterm (c : PRegularConjClasses p G) :
      pFreeClassMap k p G (MonoidAlgebra.single (rep c) (f c)) d = if c = d then f c else 0 := by
    have hc : pFreeClass p (rep c) = c := pFreeClass_of_mk_eq (hrep c)
    by_cases hcd : c = d
    · subst hcd; have h1 := pFreeClassMap_single_self (k := k) (p := p) (rep c) (f c)
      rw [hc] at h1; simp [h1]
    · simp [pFreeClassMap_single_of_ne (hc.symm ▸ hcd), hcd]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
end GroupAlgebraPrimeFinite

section GroupAlgebraFieldCharP
variable {k : Type u} {p : ℕ} {G : Type v} [Field k] [CharP k p] [Fact p.Prime]
  [Group G] [Finite G]
/-- The kernel of `pFreeClassMap k p G` is precisely `pCommRadical k p k[G]`. -/
theorem ker_pFreeClassMap : LinearMap.ker (pFreeClassMap k p G) = pCommRadical k p k[G] := by
  classical
  have : Fintype G := Fintype.ofFinite G; let M : ℕ := (Nat.card G).factorization p
  have hchar (m : ℕ) (hm : M ≤ m) (x : k[G]) :
      x ^ (p ^ m) ∈ TauCeti.commutatorSubmodule k k[G] ↔
        x ∈ LinearMap.ker (pFreeClassMap k p G) := by
    rw [← ker_conjClassSumMap, LinearMap.mem_ker, LinearMap.mem_ker]
    have hxsum : x = ∑ g : G, x.coeff g • MonoidAlgebra.single g (1 : k) := by
      conv_lhs => rw [← x.sum_coeff_single, Finsupp.sum]
      rw [← Finset.sum_subset (Finset.subset_univ x.coeff.support)]
      · exact Finset.sum_congr rfl fun g _ ↦ by rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      · intro g _ hg; rw [Finsupp.notMem_support_iff.mp hg, zero_smul]
    have hzero_diff : conjClassSumMap k G (x ^ (p ^ m)) = conjClassSumMap k G
        (∑ g : G, (x.coeff g • MonoidAlgebra.single g (1 : k)) ^ (p ^ m)) := by
      have hdiff := sum_pow_prime_pow_sub_mem_commutatorSubmodule (k := k) (p := p)
        (Finset.univ : Finset G) (fun g ↦ x.coeff g • MonoidAlgebra.single g (1 : k)) m
      rw [← hxsum, ← ker_conjClassSumMap, LinearMap.mem_ker, map_sub, sub_eq_zero] at hdiff
      exact hdiff
    have hmap_eval (c : ConjClasses G) : conjClassSumMap k G (x ^ (p ^ m)) c =
        (∑ g ∈ Finset.univ.filter (fun g : G ↦ ConjClasses.mk (g ^ (p ^ m)) = c),
          x.coeff g) ^ (p ^ m) := by
      rw [hzero_diff, map_sum, Finset.sum_apply, sum_pow_char_pow, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [smul_pow, map_smul, MonoidAlgebra.single_pow, one_pow, Pi.smul_apply, smul_eq_mul]
      by_cases hc : ConjClasses.mk (g ^ (p ^ m)) = c
      · subst hc; simp
      · simp [conjClassSumMap_single_of_ne hc, hc]
    have hfree_eval (d : PRegularConjClasses p G) : pFreeClassMap k p G x d =
        ∑ g ∈ Finset.univ.filter (fun g : G ↦ pFreeClass p g = d), x.coeff g := by
      conv_lhs => rw [hxsum]
      rw [map_sum, Finset.sum_apply, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hd : pFreeClass p g = d
      · subst hd; simp
      · simp [pFreeClassMap_single_of_ne hd, hd]
    have hpow0 : (0 : k) ^ (p ^ m) = 0 := zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · ext d; obtain ⟨s, hs⟩ := ConjClasses.exists_rep d.val
      have hfib : Finset.univ.filter (fun g : G ↦ ConjClasses.mk (g ^ (p ^ m)) =
          ConjClasses.mk (s ^ (p ^ m))) =
          Finset.univ.filter (fun g : G ↦ pFreeClass p g = d) := by
        ext g; simp [mk_pow_prime_pow_eq_iff hm, pFreeClass_of_mk_eq hs]
      have heval := congrFun h0 (ConjClasses.mk (s ^ (p ^ m)))
      rw [hmap_eval, hfib, ← hfree_eval d] at heval; exact eq_zero_of_pow_eq_zero heval
    · ext c; rw [hmap_eval]
      by_cases hne : (Finset.univ.filter (fun g : G ↦ ConjClasses.mk (g ^ (p ^ m)) = c)).Nonempty
      · obtain ⟨g₀, hg₀⟩ := hne
        have hfib : Finset.univ.filter (fun g : G ↦ ConjClasses.mk (g ^ (p ^ m)) = c) =
            Finset.univ.filter (fun g : G ↦ pFreeClass p g = pFreeClass p g₀) := by
          ext g; simp [← (Finset.mem_filter.mp hg₀).2, mk_pow_prime_pow_eq_iff hm]
        rw [hfib, ← hfree_eval (pFreeClass p g₀), congrFun h0 (pFreeClass p g₀)]; exact hpow0
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact hpow0
  ext x; rw [mem_pCommRadical_iff]
  exact ⟨fun hx ↦ ⟨M, (hchar M le_rfl x).mpr hx⟩, fun ⟨m₀, hm₀⟩ ↦
    (hchar (max m₀ M) (le_max_right m₀ M) x).mp (pow_prime_pow_mem_of_le (le_max_left m₀ M) hm₀)⟩

/-- `Module.finrank k (k[G] ⧸ pCommRadical k p k[G]) = Nat.card (PRegularConjClasses p G)`. -/
theorem finrank_quotient_pCommRadical_monoidAlgebra :
    Module.finrank k (k[G] ⧸ pCommRadical k p k[G]) = Nat.card (PRegularConjClasses p G) := by
  have : Fintype (PRegularConjClasses p G) := Fintype.ofFinite _
  let e : (k[G] ⧸ pCommRadical k p k[G]) ≃ₗ[k] (PRegularConjClasses p G → k) :=
    (Submodule.quotEquivOfEq _ _ (ker_pFreeClassMap (k := k) (p := p) (G := G)).symm).trans
      ((pFreeClassMap k p G).quotKerEquivOfSurjective pFreeClassMap_surjective)
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
end GroupAlgebraFieldCharP

/-! ### Part 4: Projective covers, PIM–simple bijection, and Brauer's counting theorem -/
section ProjectiveCoversAndBijection
variable {k : Type u} {G : Type v} [Field k] [Group G]
/-- Convert a morphism `f : X ⟶ Y` in `FDRep k G` to the underlying `k[G]`-linear map. -/
noncomputable def asModuleLinearMap {X Y : FDRep k G} (f : X ⟶ Y) :
    Representation.asModule X.ρ →ₗ[k[G]] Representation.asModule Y.ρ :=
  Representation.IntertwiningMap.equivLinearMapAsModule X.ρ Y.ρ
    { toLinearMap := f.hom.hom.hom, isIntertwining' := fun g ↦ FDRep.hom_hom_hom_comm f g }

/-- Convert a `k[G]`-linear map between underlying `asModule`s back to a morphism in `FDRep k G`. -/
noncomputable def fdRepHomOfAsModuleLinearMap {X Y : FDRep k G}
    (φ : Representation.asModule X.ρ →ₗ[k[G]] Representation.asModule Y.ρ) : X ⟶ Y :=
  let ψ := (Representation.IntertwiningMap.equivLinearMapAsModule X.ρ Y.ρ).symm φ
  { hom := FGModuleCat.ofHom ψ.toLinearMap
    comm := fun g ↦ FGModuleCat.hom_ext (ψ.isIntertwining' g) }
@[simp] theorem asModuleLinearMap_fdRepHomOfAsModuleLinearMap {X Y : FDRep k G}
    (φ : Representation.asModule X.ρ →ₗ[k[G]] Representation.asModule Y.ρ) :
    asModuleLinearMap (fdRepHomOfAsModuleLinearMap φ) = φ := by ext x; rfl
@[simp] theorem fdRepHomOfAsModuleLinearMap_asModuleLinearMap {X Y : FDRep k G} (f : X ⟶ Y) :
    fdRepHomOfAsModuleLinearMap (asModuleLinearMap f) = f := by ext x; rfl
@[simp] theorem asModuleLinearMap_id (X : FDRep k G) :
    asModuleLinearMap (𝟙 X) = LinearMap.id := by ext x; rfl
@[simp] theorem asModuleLinearMap_comp {X Y Z : FDRep k G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    asModuleLinearMap (f ≫ g) = (asModuleLinearMap g).comp (asModuleLinearMap f) := by ext x; rfl
@[simp] theorem asModuleLinearMap_zero (X Y : FDRep k G) :
    asModuleLinearMap (0 : X ⟶ Y) = 0 := by ext x; rfl
theorem asModuleLinearMap_injective {X Y : FDRep k G} :
    Function.Injective (asModuleLinearMap (X := X) (Y := Y)) :=
  Function.LeftInverse.injective fdRepHomOfAsModuleLinearMap_asModuleLinearMap

private noncomputable def fdRepIsoOfAsModuleEquiv {X Y : FDRep k G}
    (e : Representation.asModule X.ρ ≃ₗ[k[G]] Representation.asModule Y.ρ) : X ≅ Y :=
  { hom := fdRepHomOfAsModuleLinearMap e.toLinearMap
    inv := fdRepHomOfAsModuleLinearMap e.symm.toLinearMap
    hom_inv_id := asModuleLinearMap_injective (by ext x; simp)
    inv_hom_id := asModuleLinearMap_injective (by ext x; simp) }
private noncomputable def ofFiniteKGModule (M : Type w) [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] [Module.Finite k M] : FDRep k G :=
  FDRep.ofShrink (Representation.ofModule' (k := k) (G := G) M)
private noncomputable def ofFiniteKGModuleEquiv (M : Type w) [AddCommGroup M] [Module k M]
    [Module k[G] M] [IsScalarTower k k[G] M] [Module.Finite k M] :
    Representation.asModule (ofFiniteKGModule (k := k) (G := G) M).ρ ≃ₗ[k[G]] M :=
  (TauCeti.Representation.asModuleLinearEquivOfEquiv
    (FDRep.ofShrinkEquiv (Representation.ofModule' (k := k) (G := G) M))).trans
    (TauCeti.Representation.ofModule'AsModuleEquiv M)
private lemma moduleFinite_quotient_asModule (P : FDRep k G)
    (N : Submodule k[G] (Representation.asModule P.ρ)) :
    Module.Finite k (Representation.asModule P.ρ ⧸ N) :=
  Module.Finite.of_surjective (N.mkQ.restrictScalars k) (Submodule.mkQ_surjective N)
private lemma mono_fdRep_of_injective {X Y : FDRep k G} (f : X ⟶ Y)
    (hf : Function.Injective f.hom.hom.hom) : Mono f :=
  (Action.forget (FGModuleCat k) G).mono_of_mono_map
    ((forget₂ (FGModuleCat k) (ModuleCat k)).mono_of_mono_map
      ((ModuleCat.mono_iff_injective _).mpr hf))

/-- An epimorphism in `FDRep k G` is equivalent to surjectivity of its `k[G]`-linear map. -/
theorem epi_fdRep_iff_surjective {X Y : FDRep k G} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective (asModuleLinearMap f) := by
  let F : FDRep k G ⥤ ModuleCat k :=
    Action.forget (FGModuleCat k) G ⋙ forget₂ (FGModuleCat k) (ModuleCat k)
  change Epi f ↔ Function.Surjective (F.map f).hom; rw [← ModuleCat.epi_iff_surjective]
  exact ⟨fun _ ↦ F.map_epi f, fun hEpi ↦
    (Action.forget (FGModuleCat k) G).epi_of_epi_map
      ((forget₂ (FGModuleCat k) (ModuleCat k)).epi_of_epi_map hEpi)⟩

/-- Universe-polymorphic characterization of projective objects in `FDRep k G`. -/
theorem projective_fdRep_iff_moduleProjective [Finite G] (P : FDRep k G) :
    Projective P ↔ Module.Projective k[G] (Representation.asModule P.ρ) := by
  constructor
  · intro _
    have : Module.Finite k[G] (Representation.asModule P.ρ) :=
      Module.Finite.of_restrictScalars_finite k k[G] _
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' k[G] (Representation.asModule P.ρ)
    have : Module.Finite k k[G] := Module.Finite.of_basis (MonoidAlgebra.basis G k)
    have : Module.Finite k (Fin n → k[G]) := Module.Finite.pi
    let F := ofFiniteKGModule (k := k) (G := G) (Fin n → k[G])
    let eF := ofFiniteKGModuleEquiv (k := k) (G := G) (Fin n → k[G])
    let π : F ⟶ P := fdRepHomOfAsModuleLinearMap (p.comp eF.toLinearMap)
    have : Epi π := (epi_fdRep_iff_surjective π).mpr (by
      rw [asModuleLinearMap_fdRepHomOfAsModuleLinearMap]; exact hp.comp eF.surjective)
    obtain ⟨s, hs⟩ := Projective.factors (𝟙 P) π
    have : Module.Projective k[G] (Representation.asModule F.ρ) :=
      Module.Projective.of_equiv eF.symm
    exact Module.Projective.of_split (asModuleLinearMap s) (asModuleLinearMap π) (by
      rw [← asModuleLinearMap_comp, hs, asModuleLinearMap_id])
  · intro _; refine ⟨fun {X Y} f e _ ↦ ?_⟩
    obtain ⟨g, hg⟩ := Module.projective_lifting_property (asModuleLinearMap e)
      (asModuleLinearMap f) ((epi_fdRep_iff_surjective e).mp inferInstance)
    exact ⟨fdRepHomOfAsModuleLinearMap g, asModuleLinearMap_injective (by
      rw [asModuleLinearMap_comp, asModuleLinearMap_fdRepHomOfAsModuleLinearMap, hg])⟩

/-- Universe-polymorphic characterization of indecomposable objects in `FDRep k G`. -/
theorem indecomposable_fdRep_iff_isIndecomposableModule (P : FDRep k G) :
    Indecomposable P ↔ TauCeti.IsIndecomposableModule k[G] (Representation.asModule P.ρ) := by
  have : IsNoetherian k[G] (Representation.asModule P.ρ) :=
    isNoetherian_of_tower k (inferInstance : IsNoetherian k (Representation.asModule P.ρ))
  have : IsArtinian k[G] (Representation.asModule P.ρ) :=
    isArtinian_of_tower k (inferInstance : IsArtinian k (Representation.asModule P.ρ))
  rw [FDRep.indecomposable_iff_isLocalRing_end P,
    TauCeti.isIndecomposableModule_iff_isLocalRing_end
      (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)]
  let eEnd : End P ≃+* Module.End k[G] (Representation.asModule P.ρ) :=
    { toFun := fun f ↦ asModuleLinearMap f.asHom
      invFun := fun φ ↦ End.of (fdRepHomOfAsModuleLinearMap φ)
      left_inv := fun f ↦ by
        cases f; exact congrArg End.of (fdRepHomOfAsModuleLinearMap_asModuleLinearMap _)
      right_inv := fun φ ↦ asModuleLinearMap_fdRepHomOfAsModuleLinearMap φ
      map_mul' := fun f g ↦ by
        change asModuleLinearMap (g.asHom ≫ f.asHom) = _; rw [asModuleLinearMap_comp]; rfl
      map_add' := fun _ _ ↦ by ext x; rfl }
  exact ⟨fun _ ↦ eEnd.isLocalRing, fun _ ↦ eEnd.symm.isLocalRing⟩

/-- Predicate characterizing **projective indecomposable objects** (PIMs) of `FDRep k G`. -/
def IsProjIndec (P : FDRep k G) : Prop := Projective P ∧ Indecomposable P

@[simp, grind =] theorem isProjIndec_iff (P : FDRep k G) :
    IsProjIndec P ↔ Projective P ∧ Indecomposable P := Iff.rfl

/-- `IsProjIndec P` iff `P.ρ.asModule` is a projective indecomposable `k[G]`-module. -/
theorem isProjIndec_iff_module [Finite G] (P : FDRep k G) :
    IsProjIndec P ↔
      Module.Projective k[G] (Representation.asModule P.ρ) ∧
        TauCeti.IsIndecomposableModule k[G] (Representation.asModule P.ρ) := by
  rw [isProjIndec_iff, projective_fdRep_iff_moduleProjective,
    indecomposable_fdRep_iff_isIndecomposableModule]

/-- **Uniqueness of projective covers in `FDRep k G`**. -/
theorem exists_iso_of_isProjectiveCover_fdRep {M P₁ P₂ : FDRep k G} {π₁ : P₁ ⟶ M} {π₂ : P₂ ⟶ M}
    (h₁ : TauCeti.IsProjectiveCover (asModuleLinearMap π₁))
    (h₂ : TauCeti.IsProjectiveCover (asModuleLinearMap π₂)) :
    ∃ e : P₁ ≅ P₂, e.hom ≫ π₂ = π₁ := by
  obtain ⟨eMod, heMod⟩ := h₁.exists_linearEquiv h₂
  refine ⟨fdRepIsoOfAsModuleEquiv eMod, asModuleLinearMap_injective ?_⟩
  rw [asModuleLinearMap_comp]
  change (asModuleLinearMap π₂).comp (asModuleLinearMap (fdRepHomOfAsModuleLinearMap _)) = _
  rw [asModuleLinearMap_fdRepHomOfAsModuleLinearMap]; exact heMod
variable (k G) in
/-- **Isomorphism classes of projective indecomposable representations** in `FDRep k G`. -/
def ProjIndecClasses : Type _ :=
  Skeleton (ObjectProperty.FullSubcategory (IsProjIndec : ObjectProperty (FDRep k G)))

namespace ProjIndecClasses
attribute [local instance] isIsomorphicSetoid

/-- The isomorphism class of a projective indecomposable representation `P`. -/
def mk (P : FDRep k G) (hP : IsProjIndec P) : ProjIndecClasses k G :=
  toSkeleton (⟨P, hP⟩ : ObjectProperty.FullSubcategory (IsProjIndec : ObjectProperty (FDRep k G)))

@[simp, grind =] theorem mk_eq_mk_iff (P Q : FDRep k G) (hP : IsProjIndec P) (hQ : IsProjIndec Q) :
    mk P hP = mk Q hQ ↔ Nonempty (P ≅ Q) :=
  ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso
    (IsProjIndec : ObjectProperty (FDRep k G)) hP hQ

@[elab_as_elim] theorem ind {motive : ProjIndecClasses k G → Prop}
    (h : ∀ (P : FDRep k G) (hP : IsProjIndec P), motive (mk P hP))
    (c : ProjIndecClasses k G) : motive c := Quotient.ind (fun P ↦ h P.obj P.property) c

/-- Lift an isomorphism-invariant function on PIMs to `ProjIndecClasses k G`. -/
noncomputable def lift {α : Sort*} (f : ∀ (P : FDRep k G), IsProjIndec P → α)
    (hf : ∀ (P Q : FDRep k G) (hP : IsProjIndec P) (hQ : IsProjIndec Q),
      Nonempty (P ≅ Q) → f P hP = f Q hQ) : ProjIndecClasses k G → α :=
  ObjectProperty.skeletonLift _ (fun P ↦ f P.obj P.property)
    fun P Q e ↦ hf P.obj Q.obj P.property Q.property e

@[simp, grind =] theorem lift_mk {α : Sort*} {f : ∀ (P : FDRep k G), IsProjIndec P → α} {hf}
    (P : FDRep k G) (hP : IsProjIndec P) : lift f hf (mk P hP) = f P hP :=
  ObjectProperty.skeletonLift_toSkeleton _ _
end ProjIndecClasses

private lemma simple_of_isSimpleModule {X : FDRep k G}
    [IsSimpleModule k[G] (Representation.asModule X.ρ)] : Simple X := by
  rw [FDRep.simple_iff_isIrreducible, Representation.irreducible_iff_isSimpleModule_asModule]
  infer_instance

private lemma ne_zero_of_surjective_simple {P S : FDRep k G} [Simple S] {f : P ⟶ S}
    (hf : Function.Surjective (asModuleLinearMap f)) : f ≠ 0 := fun h0 ↦ by
  have := IsSimpleModule.nontrivial k[G] (Representation.asModule S.ρ)
  obtain ⟨y, hy⟩ := exists_ne (0 : Representation.asModule S.ρ)
  obtain ⟨x, hx⟩ := hf y
  rw [h0, asModuleLinearMap_zero, LinearMap.zero_apply] at hx; exact hy hx.symm

section FiniteGroup
variable [Finite G]
private lemma isArtinianRing_groupAlgebra : IsArtinianRing k[G] :=
  have : Module.Finite k k[G] := Module.Finite.of_basis (MonoidAlgebra.basis G k)
  IsArtinianRing.of_finite k k[G]

private noncomputable abbrev jacTop (P : FDRep k G) :
    Submodule k[G] (Representation.asModule P.ρ) := Ring.jacobson k[G] • ⊤

/-- **Existence of projective covers in `FDRep k G`**. -/
theorem exists_projectiveCover_fdRep (M : FDRep k G) :
    ∃ (P : FDRep k G) (π : P ⟶ M), TauCeti.IsProjectiveCover (asModuleLinearMap π) := by
  have : IsArtinianRing k[G] := isArtinianRing_groupAlgebra
  have : Module.Finite k k[G] := Module.Finite.of_basis (MonoidAlgebra.basis G k)
  have : Module.Finite k[G] (Representation.asModule M.ρ) :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' k[G] (Representation.asModule M.ρ)
  obtain ⟨Q, hQ⟩ := TauCeti.exists_isProjectiveCover_comp_subtype p hp
  have : Module.Finite k (Fin n → k[G]) := Module.Finite.pi
  have : Module.Finite k Q :=
    Module.Finite.of_injective (Q.subtype.restrictScalars k) Q.injective_subtype
  let P := ofFiniteKGModule (k := k) (G := G) Q; let eP := ofFiniteKGModuleEquiv (k := k) (G := G) Q
  refine ⟨P, fdRepHomOfAsModuleLinearMap ((p ∘ₗ Q.subtype) ∘ₗ eP.toLinearMap), ?_⟩
  rw [asModuleLinearMap_fdRepHomOfAsModuleLinearMap]
  have : Module.Projective k[G] (Representation.asModule P.ρ) :=
    have := hQ.projective; Module.Projective.of_equiv eP.symm
  refine ⟨inferInstance, hQ.surjective.comp eP.surjective, ?_⟩; rw [LinearMap.ker_comp]
  exact hQ.isSuperfluous_ker.comap eP.surjective
    (by rw [LinearMap.ker_eq_bot.mpr eP.injective]; exact TauCeti.isSuperfluous_bot)

/-- A projective cover of a simple object `S : FDRep k G` is a PIM (`IsProjIndec`). -/
theorem isProjIndec_of_isProjectiveCover_simple {P S : FDRep k G} [Simple S] {π : P ⟶ S}
    (hπ : TauCeti.IsProjectiveCover (asModuleLinearMap π)) : IsProjIndec P :=
  (isProjIndec_iff_module P).mpr ⟨hπ.projective, hπ.isIndecomposableModule⟩

/-- The simple head `P ⧸ J(k[G]) P` of `P : FDRep k G`, bundled in `FDRep k G`. -/
noncomputable def simpleHeadFDRep (P : FDRep k G) : FDRep k G :=
  have := moduleFinite_quotient_asModule P (jacTop P)
  ofFiniteKGModule (k := k) (G := G) (Representation.asModule P.ρ ⧸ jacTop P)

private noncomputable def simpleHeadAsModuleEquiv (P : FDRep k G) :
    Representation.asModule (simpleHeadFDRep P).ρ ≃ₗ[k[G]]
      (Representation.asModule P.ρ ⧸ jacTop P) :=
  have := moduleFinite_quotient_asModule P (jacTop P)
  ofFiniteKGModuleEquiv (k := k) (G := G) (Representation.asModule P.ρ ⧸ jacTop P)

/-- The canonical projection `P ⟶ simpleHeadFDRep P` in `FDRep k G`. -/
noncomputable def simpleHeadProj (P : FDRep k G) : P ⟶ simpleHeadFDRep P :=
  fdRepHomOfAsModuleLinearMap ((simpleHeadAsModuleEquiv P).symm.toLinearMap.comp (jacTop P).mkQ)

/-- The head `simpleHeadFDRep P` of a PIM `P` is simple in `FDRep k G`. -/
theorem simple_simpleHeadFDRep {P : FDRep k G} (hP : IsProjIndec P) :
    Simple (simpleHeadFDRep P) := by
  have : IsArtinianRing k[G] := isArtinianRing_groupAlgebra
  obtain ⟨_, hind⟩ := (isProjIndec_iff_module P).mp hP
  have : IsSimpleModule k[G] (Representation.asModule P.ρ ⧸ jacTop P) :=
    TauCeti.isIndecomposableModule_iff_isSimpleModule_quotient_jacobson_smul_top.mp hind
  have : IsSimpleModule k[G] (Representation.asModule (simpleHeadFDRep P).ρ) :=
    IsSimpleModule.congr (simpleHeadAsModuleEquiv P)
  exact simple_of_isSimpleModule

/-- For a PIM `P`, `simpleHeadProj P : P ⟶ simpleHeadFDRep P` is a projective cover. -/
theorem isProjectiveCover_simpleHeadProj {P : FDRep k G} (hP : IsProjIndec P) :
    TauCeti.IsProjectiveCover (asModuleLinearMap (simpleHeadProj P)) := by
  have : IsArtinianRing k[G] := isArtinianRing_groupAlgebra
  obtain ⟨_, hind⟩ := (isProjIndec_iff_module P).mp hP
  have : Simple (simpleHeadFDRep P) := simple_simpleHeadFDRep hP
  have : Nontrivial (Representation.asModule (simpleHeadFDRep P).ρ) :=
    IsSimpleModule.nontrivial k[G] _
  rw [simpleHeadProj, asModuleLinearMap_fdRepHomOfAsModuleLinearMap]
  exact hind.isProjectiveCover_of_surjective _ _
    ((simpleHeadAsModuleEquiv P).symm.surjective.comp (Submodule.mkQ_surjective _))

/-- Every nonzero morphism `f : P ⟶ S` from a PIM `P` to a simple `S` has kernel
`Ring.jacobson k[G] • ⊤`, is a projective cover, and yields `S ≅ simpleHeadFDRep P`. -/
theorem iso_simpleHeadFDRep_of_ne_zero {P S : FDRep k G} (hP : IsProjIndec P) [Simple S]
    {f : P ⟶ S} (hf : f ≠ 0) :
    LinearMap.ker (asModuleLinearMap f) =
        Ring.jacobson k[G] • (⊤ : Submodule k[G] (Representation.asModule P.ρ)) ∧
      TauCeti.IsProjectiveCover (asModuleLinearMap f) ∧ Nonempty (S ≅ simpleHeadFDRep P) := by
  have : IsArtinianRing k[G] := isArtinianRing_groupAlgebra
  obtain ⟨_, hind⟩ := (isProjIndec_iff_module P).mp hP
  have : IsSimpleModule k[G] (Representation.asModule P.ρ ⧸ jacTop P) :=
    TauCeti.isIndecomposableModule_iff_isSimpleModule_quotient_jacobson_smul_top.mp hind
  have hf_mod : asModuleLinearMap f ≠ 0 :=
    fun h0 ↦ hf (asModuleLinearMap_injective (by rw [h0, asModuleLinearMap_zero]))
  have hsurj : Function.Surjective (asModuleLinearMap f) := by
    rw [← LinearMap.range_eq_top]
    exact (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot ↦
      hf_mod (LinearMap.range_eq_bot.mp hbot)
  have : Nontrivial (Representation.asModule S.ρ) := IsSimpleModule.nontrivial k[G] _
  exact ⟨TauCeti.ker_eq_jacobson_smul_top_of_ne_zero hf_mod,
    hind.isProjectiveCover_of_surjective _ _ hsurj,
    ⟨fdRepIsoOfAsModuleEquiv (((hind.quotientJacobsonEquivOfSurjective _ _ hsurj).symm).trans
      (simpleHeadAsModuleEquiv P).symm)⟩⟩

/-- **Explicit bijection between isomorphism classes of PIMs and simple representations**
(Serre §§14.3–14.4), over any field `k` and finite group `G`. -/
noncomputable def projIndecClassesEquivSimpleClasses :
    ProjIndecClasses k G ≃ TauCeti.SimpleClasses (FDRep k G) where
  toFun := ProjIndecClasses.lift
    (fun P hP ↦ @TauCeti.SimpleClasses.classOf (FDRep k G) _ _
      (simpleHeadFDRep P) (simple_simpleHeadFDRep hP))
    (fun P Q hP hQ ⟨e⟩ ↦ by
      let : Simple (simpleHeadFDRep P) := simple_simpleHeadFDRep hP
      let : Simple (simpleHeadFDRep Q) := simple_simpleHeadFDRep hQ
      rw [TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
      have hne : e.inv ≫ simpleHeadProj P ≠ 0 := fun h0 ↦
        ne_zero_of_surjective_simple (isProjectiveCover_simpleHeadProj hP).surjective (by
          rw [← Category.id_comp (simpleHeadProj P), ← e.hom_inv_id, Category.assoc, h0, comp_zero])
      exact (iso_simpleHeadFDRep_of_ne_zero hQ hne).2.2)
  invFun S :=
    let cov := exists_projectiveCover_fdRep S.repr
    ProjIndecClasses.mk cov.choose
      (isProjIndec_of_isProjectiveCover_simple cov.choose_spec.choose_spec)
  left_inv c := by
    induction c using ProjIndecClasses.ind with
    | h P hP =>
      let : Simple (simpleHeadFDRep P) := simple_simpleHeadFDRep hP
      let S := TauCeti.SimpleClasses.classOf (simpleHeadFDRep P)
      let eIso : S.repr ≅ simpleHeadFDRep P := TauCeti.SimpleClasses.classOfReprIso _
      let eMod : Representation.asModule (simpleHeadFDRep P).ρ ≃ₗ[k[G]]
          Representation.asModule S.repr.ρ :=
        LinearEquiv.ofLinearMap (asModuleLinearMap eIso.inv) (asModuleLinearMap eIso.hom)
          (by rw [← asModuleLinearMap_comp, Iso.hom_inv_id, asModuleLinearMap_id])
          (by rw [← asModuleLinearMap_comp, Iso.inv_hom_id, asModuleLinearMap_id])
      have hinj : Function.Injective (asModuleLinearMap eIso.inv) := eMod.injective
      have hcov2 : TauCeti.IsProjectiveCover
          (asModuleLinearMap (simpleHeadProj P ≫ eIso.inv)) := by
        rw [asModuleLinearMap_comp]
        exact (isProjectiveCover_simpleHeadProj hP).comp eMod.surjective
          (by rw [LinearMap.ker_eq_bot.mpr hinj]; exact TauCeti.isSuperfluous_bot)
      dsimp only; rw [ProjIndecClasses.lift_mk, ProjIndecClasses.mk_eq_mk_iff]
      exact ⟨(exists_iso_of_isProjectiveCover_fdRep
        (exists_projectiveCover_fdRep S.repr).choose_spec.choose_spec hcov2).choose⟩
  right_inv S := by
    dsimp only; rw [ProjIndecClasses.lift_mk]
    have hπ := (exists_projectiveCover_fdRep S.repr).choose_spec.choose_spec
    have hP := isProjIndec_of_isProjectiveCover_simple hπ
    let : Simple (simpleHeadFDRep (exists_projectiveCover_fdRep S.repr).choose) :=
      simple_simpleHeadFDRep hP
    obtain ⟨e⟩ := (iso_simpleHeadFDRep_of_ne_zero hP
      (ne_zero_of_surjective_simple hπ.surjective)).2.2
    conv_rhs => rw [← TauCeti.SimpleClasses.classOf_repr S]
    rw [TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]; exact ⟨e.symm⟩

/-- Explicit bijection between `ProjIndecClasses k G` and `TauCeti.SimpleFDRepClasses k G`. -/
noncomputable def projIndecClassesEquivSimpleFDRepClasses :
    ProjIndecClasses k G ≃ TauCeti.SimpleFDRepClasses k G :=
  projIndecClassesEquivSimpleClasses.trans (TauCeti.simpleFDRepClassesEquivSimpleClasses k G).symm

private lemma isSimpleModule_of_torsion {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]
    {M : Type*} [AddCommGroup M] [Module R M] (hM : Module.IsTorsionBySet R M I) :
    let _ := hM.module
    IsSimpleModule (R ⧸ I) M ↔ IsSimpleModule R M := by
  let _ := hM.module
  let e : Submodule (R ⧸ I) M ≃o Submodule R M :=
    { toFun := fun N ↦ ⟨⟨⟨N, N.add_mem'⟩, N.zero_mem'⟩, fun r _ hx ↦
        N.smul_mem (Ideal.Quotient.mk I r) hx⟩
      invFun := fun N ↦ ⟨⟨⟨N, N.add_mem'⟩, N.zero_mem'⟩, fun q _ hx ↦
        let ⟨r, hr⟩ := Ideal.Quotient.mk_surjective q; hr ▸ N.smul_mem r hx⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact { toNontrivial := e.injective.nontrivial
            eq_bot_or_eq_top := fun N ↦ (eq_bot_or_eq_top (e.symm N)).imp
              (fun h0 ↦ by rw [← e.apply_symm_apply N, h0]; exact e.map_bot)
              (fun h1 ↦ by rw [← e.apply_symm_apply N, h1]; exact e.map_top) }
  · exact { toNontrivial := e.symm.injective.nontrivial
            eq_bot_or_eq_top := fun N ↦ (eq_bot_or_eq_top (e N)).imp
              (fun h0 ↦ e.injective (h0.trans e.map_bot.symm))
              (fun h1 ↦ e.injective (h1.trans e.map_top.symm)) }

/-- Bijection between simple isomorphism classes in `FDRep k G` and simple left-ideal classes
of `k[G] ⧸ Ring.jacobson k[G]`. -/
noncomputable def simpleClassesEquivQuotientJacobson :
    TauCeti.SimpleClasses (FDRep k G) ≃
      TauCeti.SimpleSubmoduleClasses (k[G] ⧸ Ring.jacobson k[G]) (k[G] ⧸ Ring.jacobson k[G]) := by
  have : IsArtinianRing k[G] := isArtinianRing_groupAlgebra
  have : Module.Finite k k[G] := Module.Finite.of_basis (MonoidAlgebra.basis G k)
  let J := Ring.jacobson k[G]; let Rbar := k[G] ⧸ J
  have htor (S : TauCeti.SimpleClasses (FDRep k G)) :
      Module.IsTorsionBySet k[G] (Representation.asModule S.repr.ρ) J :=
    fun m ⟨r, hr⟩ ↦ Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator (R := k[G])
        (M := Representation.asModule S.repr.ρ) hr) m
  let toRbar (S : TauCeti.SimpleClasses (FDRep k G)) : TauCeti.SimpleSubmoduleClasses Rbar Rbar :=
    let : Module Rbar (Representation.asModule S.repr.ρ) := (htor S).module
    have : IsSimpleModule Rbar (Representation.asModule S.repr.ρ) :=
      (isSimpleModule_of_torsion (htor S)).mpr inferInstance
    TauCeti.simpleModuleClass Rbar (Representation.asModule S.repr.ρ)
  refine Equiv.ofBijective toRbar ⟨fun S₁ S₂ h ↦ ?_, fun c ↦ ?_⟩
  · let : Module Rbar (Representation.asModule S₁.repr.ρ) := (htor S₁).module
    let : Module Rbar (Representation.asModule S₂.repr.ρ) := (htor S₂).module
    have : IsSimpleModule Rbar (Representation.asModule S₁.repr.ρ) :=
      (isSimpleModule_of_torsion (htor S₁)).mpr inferInstance
    have : IsSimpleModule Rbar (Representation.asModule S₂.repr.ρ) :=
      (isSimpleModule_of_torsion (htor S₂)).mpr inferInstance
    obtain ⟨eRbar⟩ := TauCeti.simpleModuleClass_eq_iff.mp h
    rw [TauCeti.SimpleClasses.eq_iff_nonempty_iso, TauCeti.nonempty_fdRepIso_iff,
      TauCeti.Representation.nonempty_equiv_iff]
    exact ⟨⟨⟨⟨eRbar, eRbar.map_add⟩, fun r x ↦ eRbar.map_smul (Ideal.Quotient.mk J r) x⟩,
      eRbar.symm, eRbar.left_inv, eRbar.right_inv⟩⟩
  · induction c using TauCeti.SimpleSubmoduleClasses.ind with
    | mk I hI =>
      have : Module.Finite k Rbar := Module.Finite.of_surjective
        (Ideal.Quotient.mkₐ k J).toLinearMap (Ideal.Quotient.mkₐ_surjective k J)
      have : Module.Finite k I :=
        Module.Finite.of_injective (I.subtype.restrictScalars k) I.injective_subtype
      have htorI : Module.IsTorsionBySet k[G] I J := fun x ⟨r, hr⟩ ↦ Subtype.ext <| by
        change Ideal.Quotient.mk J r * x.val = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_mul]
      have : IsSimpleModule k[G] I := by
        have hmod : htorI.module = (inferInstance : Module Rbar I) := by
          ext r x; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r; rfl
        exact (isSimpleModule_of_torsion htorI).mp (hmod ▸ hI)
      let X := ofFiniteKGModule (k := k) (G := G) I
      let eX := ofFiniteKGModuleEquiv (k := k) (G := G) I
      have : IsSimpleModule k[G] (Representation.asModule X.ρ) := IsSimpleModule.congr eX
      have : Simple X := simple_of_isSimpleModule
      refine ⟨TauCeti.SimpleClasses.classOf X, ?_⟩
      let S := TauCeti.SimpleClasses.classOf X
      let : Module Rbar (Representation.asModule S.repr.ρ) := (htor S).module
      have : IsSimpleModule Rbar (Representation.asModule S.repr.ρ) :=
        (isSimpleModule_of_torsion (htor S)).mpr inferInstance
      change TauCeti.simpleModuleClass Rbar (Representation.asModule S.repr.ρ) = .mk I
      rw [TauCeti.simpleModuleClass_eq_mk_iff]
      let eAll := (TauCeti.Representation.asModuleLinearEquivOfEquiv
        (FDRep.isoToEquiv (TauCeti.SimpleClasses.classOfReprIso X))).trans eX
      exact ⟨⟨⟨⟨eAll, eAll.map_add⟩, fun r x ↦
        let ⟨a, ha⟩ := Ideal.Quotient.mk_surjective r; ha ▸ eAll.map_smul a x⟩,
        eAll.symm, eAll.left_inv, eAll.right_inv⟩⟩

/-- Over any field `k` and finite group `G`, `TauCeti.SimpleClasses (FDRep k G)` is finite. -/
theorem finite_simpleClasses : Finite (TauCeti.SimpleClasses (FDRep k G)) :=
  have : IsArtinianRing k[G] := isArtinianRing_groupAlgebra
  Finite.of_equiv _ (simpleClassesEquivQuotientJacobson (k := k) (G := G)).symm

/-- Over any field `k` and finite group `G`, `TauCeti.SimpleFDRepClasses k G` is finite. -/
theorem finite_simpleFDRepClasses : Finite (TauCeti.SimpleFDRepClasses k G) :=
  have : Finite (TauCeti.SimpleClasses (FDRep k G)) := finite_simpleClasses
  Finite.of_equiv _ (TauCeti.simpleFDRepClassesEquivSimpleClasses k G).symm

/-- Over any field `k` and finite group `G`, `ProjIndecClasses k G` is finite. -/
instance instFiniteProjIndecClasses : Finite (ProjIndecClasses k G) :=
  have : Finite (TauCeti.SimpleClasses (FDRep k G)) := finite_simpleClasses
  Finite.of_equiv _ projIndecClassesEquivSimpleClasses.symm
theorem card_projIndecClasses_eq_card_simpleClasses :
    Nat.card (ProjIndecClasses k G) = Nat.card (TauCeti.SimpleClasses (FDRep k G)) :=
  Nat.card_congr projIndecClassesEquivSimpleClasses
theorem card_projIndecClasses_eq_card_simpleFDRepClasses :
    Nat.card (ProjIndecClasses k G) = Nat.card (TauCeti.SimpleFDRepClasses k G) :=
  Nat.card_congr projIndecClassesEquivSimpleFDRepClasses

/-- **Brauer's Counting Theorem** (Serre §15.5, Theorem 32): over an algebraically closed field
`k` of prime characteristic `p`, `Nat.card (SimpleClasses (FDRep k G))` equals
`Nat.card (PRegularConjClasses p G)`. -/
theorem card_simpleClasses_eq_card_pRegularConjClasses (p : ℕ) [IsAlgClosed k] [CharP k p]
    [Fact p.Prime] :
    Nat.card (TauCeti.SimpleClasses (FDRep k G)) = Nat.card (PRegularConjClasses p G) := by
  have : Module.Finite k k[G] := Module.Finite.of_basis (MonoidAlgebra.basis G k)
  rw [Nat.card_congr (simpleClassesEquivQuotientJacobson (k := k) (G := G)),
    ← finrank_quotient_pCommRadical_eq_card_simpleSubmoduleClasses (k := k) (A := k[G]) (p := p),
    finrank_quotient_pCommRadical_monoidAlgebra]

/-- **Brauer's Counting Theorem** (`SimpleFDRepClasses` form). -/
theorem card_simpleFDRepClasses_eq_card_pRegularConjClasses (p : ℕ) [IsAlgClosed k] [CharP k p]
    [Fact p.Prime] :
    Nat.card (TauCeti.SimpleFDRepClasses k G) = Nat.card (PRegularConjClasses p G) := by
  rw [Nat.card_congr (TauCeti.simpleFDRepClassesEquivSimpleClasses k G)]
  exact card_simpleClasses_eq_card_pRegularConjClasses p

/-- **Brauer's Counting Theorem for PIMs**: `Nat.card (ProjIndecClasses k G)` equals
`Nat.card (PRegularConjClasses p G)`. -/
theorem card_projIndecClasses_eq_card_pRegularConjClasses (p : ℕ) [IsAlgClosed k] [CharP k p]
    [Fact p.Prime] :
    Nat.card (ProjIndecClasses k G) = Nat.card (PRegularConjClasses p G) := by
  rw [card_projIndecClasses_eq_card_simpleClasses]
  exact card_simpleClasses_eq_card_pRegularConjClasses p
end FiniteGroup
end ProjectiveCoversAndBijection

/-! ### Part 5: Projective tensor ideal, PIM direct summands, and subquotient splitting -/
private def tensorEquivTprod {k : Type u} {G : Type v} [Field k] [Group G] (A B : FDRep k G) :
    Representation.Equiv (A ⊗ B).ρ (Representation.tprod A.ρ B.ρ) where
  toLinearEquiv := LinearEquiv.refl k _
  isIntertwining' g := LinearMap.ext fun x ↦
    congrFun (congrArg DFunLike.coe (FDRep.tensor_ρ A B g)) x

/-- Bridge to `TauCeti.fdRepTensorProjObj`: `projObjToFDRep (fdRepTensorProjObj V P)` is
isomorphic to `V ⊗ projObjToFDRep P`. -/
noncomputable def projObjToFDRepTensorProjObjIso {k G : Type u} [Field k] [Group G]
    [Finite G] (V : FDRep k G) (P : (TauCeti.finiteProjectiveModules k[G]).FullSubcategory) :
    TauCeti.projObjToFDRep (TauCeti.fdRepTensorProjObj V P) ≅ V ⊗ TauCeti.projObjToFDRep P := by
  let : Module k P.obj := Module.restrictScalars k k[G] P.obj
  have : IsScalarTower k k[G] P.obj := IsScalarTower.restrictScalars k k[G] P.obj
  have : Module.Finite k P.obj := Module.Finite.trans k[G] P.obj
  let ρP := Representation.ofModule' (k := k) (G := G) P.obj
  let M := (TauCeti.fdRepTensorProjObj V P).obj
  let : Module k M := Module.restrictScalars k k[G] M
  have : IsScalarTower k k[G] M := IsScalarTower.restrictScalars k k[G] M
  let e1 : Representation.asModule (TauCeti.projObjToFDRep (TauCeti.fdRepTensorProjObj V P)).ρ
      ≃ₗ[k[G]] Representation.asModule (Representation.tprod V.ρ ρP) :=
    (TauCeti.Representation.ofModule'AsModuleEquiv M).trans
      (eqToIso (TauCeti.fdRepTensorProjObj_obj V P)).toLinearEquiv
  exact fdRepIsoOfAsModuleEquiv (e1.trans (TauCeti.Representation.asModuleLinearEquivOfEquiv
    (tensorEquivTprod V (TauCeti.projObjToFDRep P))).symm)

private lemma nontrivial_of_simple {k : Type u} {G : Type v} [Field k] [Group G]
    (X : FDRep k G) [Simple X] : Nontrivial X :=
  have := IsSimpleModule.nontrivial k[G] (Representation.asModule X.ρ)
  (Representation.asModuleEquiv X.ρ).injective.nontrivial

section ProjectiveTensorSummands
variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]
/-- Tensoring a projective `P : FDRep k G` on the right with any `V` yields projective `P ⊗ V`. -/
theorem projective_tensor_left (P V : FDRep k G) [Projective P] : Projective (P ⊗ V) := by
  rw [projective_fdRep_iff_moduleProjective]
  have := (projective_fdRep_iff_moduleProjective P).mp inferInstance
  exact Module.Projective.of_equiv
    (TauCeti.Representation.asModuleLinearEquivOfEquiv (tensorEquivTprod P V)).symm

/-- Tensoring any `V : FDRep k G` on the right with projective `P` yields projective `V ⊗ P`. -/
theorem projective_tensor_right (V P : FDRep k G) [Projective P] : Projective (V ⊗ P) :=
  Projective.of_iso (β_ P V) (projective_tensor_left P V)

/-- **Serre §14.4 PIM tensor-summand theorem (right simple factor)**: if `P` is projective and
nonzero and `P'` is a PIM, then `P'` is a direct summand of `P ⊗ X` for some simple `X`. -/
theorem exists_simple_retract_tensor_left (P P' : FDRep k G) [Projective P] [Nontrivial P]
    (hP' : IsProjIndec P') :
    ∃ (X : FDRep k G) (_ : Simple X) (i : P' ⟶ P ⊗ X) (r : P ⊗ X ⟶ P'), i ≫ r = 𝟙 P' := by
  let S : FDRep k G := simpleHeadFDRep P'; have : Simple S := simple_simpleHeadFDRep hP'
  have : Nontrivial S := nontrivial_of_simple S
  let H : Representation k G (P →ₗ[k] S) := Representation.linHom P.ρ S.ρ
  have : Nontrivial (P →ₗ[k] S) := by
    let b := Module.Basis.ofVectorSpace k P
    have ⟨i₀⟩ : Nonempty (Module.Basis.ofVectorSpaceIndex k P) := by
      by_contra h; have : IsEmpty _ := not_nonempty_iff.mp h
      obtain ⟨v, hv⟩ := exists_ne (0 : P); exact hv (b.repr.injective (Subsingleton.elim _ _))
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    exact ⟨⟨(b.coord i₀).smulRight s, 0, fun h ↦ hs (by simpa using LinearMap.congr_fun h (b i₀))⟩⟩
  have : IsArtinian k[G] H.asModule :=
    isArtinian_of_tower k (inferInstance : IsArtinian k H.asModule)
  have : Nontrivial H.asModule := (Representation.asModuleEquiv H).symm.injective.nontrivial
  obtain ⟨Wmod, hWatom, -⟩ :=
    (IsAtomic.eq_bot_or_exists_atom_le (⊤ : Submodule k[G] H.asModule)).resolve_left
      (bot_lt_top (α := Submodule k[G] H.asModule)).ne'
  have : IsSimpleModule k[G] Wmod := isSimpleModule_iff_isAtom.mpr hWatom
  let eH := Representation.asModuleEquiv H
  let W : Subrepresentation H :=
    { toSubmodule := (Wmod.restrictScalars k).map eH.toLinearMap
      apply_mem_toSubmodule := fun g f ⟨x, hx, hxf⟩ ↦
        ⟨MonoidAlgebra.single g (1 : k) • x, Submodule.smul_mem Wmod _ hx, by
          subst hxf; simp [eH]; rfl⟩ }
  let X : FDRep k G := FDRep.of W.toRepresentation
  have hWsub : W.asSubmodule = Wmod := by
    ext x; change (x : P →ₗ[k] S) ∈ (Wmod.restrictScalars k).map eH.toLinearMap ↔ x ∈ Wmod
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ (eH.injective (by simpa [eH] using hyx)) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have : IsSimpleModule k[G] (Representation.asModule X.ρ) :=
    IsSimpleModule.congr (W.asModuleEquivAsSubmodule.trans (LinearEquiv.ofEq _ _ hWsub))
  have : Simple X := simple_of_isSimpleModule
  let evLin : (P ⊗ X : FDRep k G) →ₗ[k] S := TensorProduct.lift
    { toFun := fun v ↦ ⟨⟨fun f ↦ f.val v, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      map_add' := fun v₁ v₂ ↦ LinearMap.ext fun f ↦ f.val.map_add v₁ v₂
      map_smul' := fun c v ↦ LinearMap.ext fun f ↦ f.val.map_smul c v }
  let ev : P ⊗ X ⟶ S :=
    { hom := FGModuleCat.ofHom evLin
      comm := fun g ↦ FGModuleCat.hom_ext <| TensorProduct.ext' fun v f ↦ by
        change evLin ((P ⊗ X).ρ g (TensorProduct.tmul k v f)) =
          S.ρ g (evLin (TensorProduct.tmul k v f))
        rw [FDRep.tensor_ρ, TensorProduct.map_tmul]
        change S.ρ g (f.val (P.ρ g⁻¹ (P.ρ g v))) = S.ρ g (f.val v)
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] }
  have hev_ne : ev ≠ 0 := by
    have : Nontrivial X := nontrivial_of_simple X; obtain ⟨f, hf⟩ := exists_ne (0 : X)
    obtain ⟨v, hv⟩ : ∃ v : P, f.val v ≠ 0 := by
      by_contra h; push Not at h; exact hf (Subtype.ext (LinearMap.ext h))
    intro hev0
    have h0 := congrArg (fun φ : P ⊗ X ⟶ S ↦ φ.hom.hom.hom (TensorProduct.tmul k v f)) hev0
    change f.val v = 0 at h0; exact hv h0
  have hev_surj : Function.Surjective (asModuleLinearMap ev) := by
    rw [← LinearMap.range_eq_top]
    exact (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot ↦ hev_ne
      (asModuleLinearMap_injective (by rw [LinearMap.range_eq_bot.mp hbot, asModuleLinearMap_zero]))
  have : Projective (P ⊗ X) := projective_tensor_left P X
  have := (projective_fdRep_iff_moduleProjective (P ⊗ X)).mp inferInstance
  obtain ⟨rMod, _, hr_surj⟩ := (isProjectiveCover_simpleHeadProj hP').exists_surjective hev_surj
  let r : P ⊗ X ⟶ P' := fdRepHomOfAsModuleLinearMap rMod
  have : Epi r := (epi_fdRep_iff_surjective r).mpr
    (by rw [asModuleLinearMap_fdRepHomOfAsModuleLinearMap]; exact hr_surj)
  have : Projective P' := hP'.1; obtain ⟨i, hi⟩ := Projective.factors (𝟙 P') r
  exact ⟨X, inferInstance, i, r, hi⟩

/-- **Serre §14.4 PIM tensor-summand theorem (left simple factor)**. -/
theorem exists_simple_retract_tensor_right (P P' : FDRep k G) [Projective P] [Nontrivial P]
    (hP' : IsProjIndec P') :
    ∃ (X : FDRep k G) (_ : Simple X) (i : P' ⟶ X ⊗ P) (r : X ⊗ P ⟶ P'), i ≫ r = 𝟙 P' := by
  obtain ⟨X, hX, i, r, hir⟩ := exists_simple_retract_tensor_left P P' hP'
  exact ⟨X, hX, i ≫ (β_ P X).hom, (β_ P X).inv ≫ r, by
    rw [Category.assoc, Iso.hom_inv_id_assoc, hir]⟩

/-- Tensoring a monomorphism `f : A ⟶ B` on the right with projective `P` splits. -/
theorem isSplitMono_tensorRight_of_mono {A B : FDRep k G} (f : A ⟶ B) [Mono f]
    (P : FDRep k G) [Projective P] : IsSplitMono (f ▷ P) := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hSP := FDRep.shortExact_map_tensorRight (ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel f)) inferInstance inferInstance) P
  have : Projective (S.map (tensorRight P)).X₃ := projective_tensor_right _ P
  have : Epi (S.map (tensorRight P)).g := hSP.epi_g
  exact hSP.isSplitMono_f_iff_isSplitEpi_g.mpr
    (IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 _) _, Projective.factorThru_comp _ _⟩)

/-- Tensoring an epimorphism `g : B ⟶ C` on the right with projective `P` splits. -/
theorem isSplitEpi_tensorRight_of_epi {B C : FDRep k G} (g : B ⟶ C) [Epi g]
    (P : FDRep k G) [Projective P] : IsSplitEpi (g ▷ P) := by
  let S := ShortComplex.mk (kernel.ι g) g (kernel.condition g)
  have hSP := FDRep.shortExact_map_tensorRight (ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_f_is_kernel S (kernelIsKernel g)) inferInstance inferInstance) P
  have : Projective (C ⊗ P) := projective_tensor_right C P; have : Epi (g ▷ P) := hSP.epi_g
  exact IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 _) (g ▷ P), Projective.factorThru_comp _ _⟩

/-- Categorical subquotient tensor-splitting: for `inc : U ↪ V`, `proj : U ↠ S`, and projective
`P`, `S ⊗ P` is a direct summand of `V ⊗ P`. -/
theorem exists_retract_tensor_right_of_mono_epi {U V S : FDRep k G} (P : FDRep k G) [Projective P]
    (inc : U ⟶ V) [Mono inc] (proj : U ⟶ S) [Epi proj] :
    ∃ (i : S ⊗ P ⟶ V ⊗ P) (r : V ⊗ P ⟶ S ⊗ P), i ≫ r = 𝟙 (S ⊗ P) := by
  have : IsSplitMono (inc ▷ P) := isSplitMono_tensorRight_of_mono inc P
  have : IsSplitEpi (proj ▷ P) := isSplitEpi_tensorRight_of_epi proj P
  refine ⟨section_ (proj ▷ P) ≫ (inc ▷ P), retraction (inc ▷ P) ≫ (proj ▷ P), ?_⟩
  rw [Category.assoc, IsSplitMono.id_assoc (inc ▷ P), IsSplitEpi.id (proj ▷ P)]

/-- **Subquotient tensor-splitting lemma (right projective factor)**. -/
theorem exists_retract_tensor_right_of_subquotient {V S : FDRep k G} (P : FDRep k G) [Projective P]
    {W₁ W₂ : Submodule k[G] (Representation.asModule V.ρ)}
    (e : Representation.asModule S.ρ ≃ₗ[k[G]] (W₂ ⧸ W₁.submoduleOf W₂)) :
    ∃ (i : S ⊗ P ⟶ V ⊗ P) (r : V ⊗ P ⟶ S ⊗ P), i ≫ r = 𝟙 (S ⊗ P) := by
  have : Module.Finite k W₂ :=
    Module.Finite.of_injective (W₂.subtype.restrictScalars k) W₂.injective_subtype
  let U := ofFiniteKGModule (k := k) (G := G) W₂
  let eU := ofFiniteKGModuleEquiv (k := k) (G := G) W₂
  let inc : U ⟶ V := fdRepHomOfAsModuleLinearMap (W₂.subtype.comp eU.toLinearMap)
  have : Mono inc := mono_fdRep_of_injective inc (by
    change Function.Injective (asModuleLinearMap inc)
    rw [asModuleLinearMap_fdRepHomOfAsModuleLinearMap]
    exact W₂.injective_subtype.comp eU.injective)
  let proj : U ⟶ S := fdRepHomOfAsModuleLinearMap
    (e.symm.toLinearMap.comp ((W₁.submoduleOf W₂).mkQ.comp eU.toLinearMap))
  have : Epi proj := (epi_fdRep_iff_surjective proj).mpr (by
    rw [asModuleLinearMap_fdRepHomOfAsModuleLinearMap]
    exact e.symm.surjective.comp ((Submodule.mkQ_surjective _).comp eU.surjective))
  exact exists_retract_tensor_right_of_mono_epi P inc proj
/-- **Subquotient tensor-splitting lemma (left projective factor)**. -/
theorem exists_retract_tensor_left_of_subquotient {V S : FDRep k G} (P : FDRep k G) [Projective P]
    {W₁ W₂ : Submodule k[G] (Representation.asModule V.ρ)}
    (e : Representation.asModule S.ρ ≃ₗ[k[G]] (W₂ ⧸ W₁.submoduleOf W₂)) :
    ∃ (i : P ⊗ S ⟶ P ⊗ V) (r : P ⊗ V ⟶ P ⊗ S), i ≫ r = 𝟙 (P ⊗ S) := by
  obtain ⟨i, r, hir⟩ := exists_retract_tensor_right_of_subquotient P e
  exact ⟨(β_ P S).hom ≫ i ≫ (β_ V P).hom, (β_ V P).inv ≫ r ≫ (β_ P S).inv, by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]; rw [reassoc_of% hir, Iso.hom_inv_id]⟩
/-- **Subrepresentation-quotient tensor-splitting lemma**. -/
theorem exists_retract_tensor_right_of_subrepresentation_quotient {V S : FDRep k G}
    (P : FDRep k G) [Projective P] (W₂ : Subrepresentation V.ρ)
    (W₁ : Subrepresentation W₂.toRepresentation) (e : Representation.Equiv S.ρ W₁.quotient) :
    ∃ (i : S ⊗ P ⟶ V ⊗ P) (r : V ⊗ P ⟶ S ⊗ P), i ≫ r = 𝟙 (S ⊗ P) := by
  let U : FDRep k G := FDRep.of W₂.toRepresentation
  let inc : U ⟶ V :=
    { hom := FGModuleCat.ofHom W₂.toSubmodule.subtype
      comm := fun _ ↦ FGModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl }
  have : Mono inc := mono_fdRep_of_injective inc W₂.toSubmodule.injective_subtype
  let proj : U ⟶ S :=
    { hom := FGModuleCat.ofHom (e.symm.toLinearMap.comp W₁.toSubmodule.mkQ)
      comm := fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦
        LinearMap.congr_fun (e.symm.isIntertwining' g) (Submodule.Quotient.mk x) }
  have : Epi proj := (Action.forget (FGModuleCat k) G).epi_of_epi_map
    ((forget₂ (FGModuleCat k) (ModuleCat k)).epi_of_epi_map ((ModuleCat.epi_iff_surjective _).mpr
      (e.symm.surjective.comp (Submodule.mkQ_surjective _))))
  exact exists_retract_tensor_right_of_mono_epi P inc proj
end ProjectiveTensorSummands

/-! ### Part 6: Concrete non-vacuity witness on `Equiv.Perm (Fin 3)` in characteristic `2` -/
private lemma charP_algClosure_zmod_two : CharP (AlgebraicClosure (ZMod 2)) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2
/-- `S₃ = Equiv.Perm (Fin 3)` has exactly `2` `2`-regular conjugacy classes. -/
theorem card_pRegularConjClasses_perm_fin_three_two :
    Nat.card (PRegularConjClasses 2 (Equiv.Perm (Fin 3))) = 2 := by
  classical
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ_ord : orderOf σ = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one (by decide : σ ^ 3 = 1))).elim
      (fun h1 ↦ ((by decide : σ ≠ 1) (orderOf_eq_one_iff.mp h1)).elim) id
  let mkReg (g : Equiv.Perm (Fin 3)) (h : ¬ 2 ∣ orderOf g) :
      PRegularConjClasses 2 (Equiv.Perm (Fin 3)) :=
    ⟨ConjClasses.mk g, (isPRegularConjClass_mk_iff 2 _).mpr <|
      (MonoidAlgebra.isPRegularElem_of_prime_iff Nat.prime_two _).mpr
        ⟨isOfFinOrder_of_finite g, h⟩⟩
  let c₁ := mkReg 1 (by simp); let c₂ := mkReg σ (by rw [hσ_ord]; decide)
  have hne : c₁ ≠ c₂ := fun h ↦ by
    obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val h))
    exact (by decide : (1 : Equiv.Perm (Fin 3)) ≠ σ) (by simpa using hu)
  have hmem (c : PRegularConjClasses 2 (Equiv.Perm (Fin 3))) : c = c₁ ∨ c = c₂ := by
    obtain ⟨g, hg⟩ := ConjClasses.exists_rep c.val
    have hreg : ¬ 2 ∣ orderOf g := ((MonoidAlgebra.isPRegularElem_of_prime_iff Nat.prime_two _).mp
      ((isPRegularConjClass_mk_iff 2 _).mp (hg ▸ c.property))).2
    rcases (by decide : ∀ x : Equiv.Perm (Fin 3), x = 1 ∨ x = σ ∨ x = σ⁻¹ ∨ x ^ 2 = 1) g with
      rfl | rfl | rfl | hsq
    · exact Or.inl (Subtype.ext hg.symm)
    · exact Or.inr (Subtype.ext hg.symm)
    · exact Or.inr (Subtype.ext (hg.symm.trans (ConjClasses.mk_eq_mk_iff_isConj.mpr
        (isConj_iff.mpr ⟨Equiv.swap 0 1, by decide⟩))))
    · rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq) with h1 | h2
      · rw [orderOf_eq_one_iff.mp h1] at hg; exact Or.inl (Subtype.ext hg.symm)
      · exact (hreg (by rw [h2])).elim
  let f : Fin 2 → PRegularConjClasses 2 (Equiv.Perm (Fin 3)) := ![c₁, c₂]
  have hbij : Function.Bijective f :=
    ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [f],
     fun c ↦ (hmem c).elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_fin]
/-- Over `AlgebraicClosure (ZMod 2)`, `FDRep` of `S₃` has `2` simple isomorphism classes. -/
theorem card_simpleClasses_algClosure_zmod_two_perm_fin_three :
    Nat.card (TauCeti.SimpleClasses (FDRep (AlgebraicClosure (ZMod 2)) (Equiv.Perm (Fin 3)))) =
      2 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP (AlgebraicClosure (ZMod 2)) 2 := charP_algClosure_zmod_two
  (card_simpleClasses_eq_card_pRegularConjClasses 2).trans
    card_pRegularConjClasses_perm_fin_three_two
/-- Over `AlgebraicClosure (ZMod 2)`, `FDRep` of `S₃` has `2` PIM isomorphism classes. -/
theorem card_projIndecClasses_algClosure_zmod_two_perm_fin_three :
    Nat.card (ProjIndecClasses (AlgebraicClosure (ZMod 2)) (Equiv.Perm (Fin 3))) = 2 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP (AlgebraicClosure (ZMod 2)) 2 := charP_algClosure_zmod_two
  (card_projIndecClasses_eq_card_pRegularConjClasses 2).trans
    card_pRegularConjClasses_perm_fin_three_two
end RepresentationTheory.Modular
