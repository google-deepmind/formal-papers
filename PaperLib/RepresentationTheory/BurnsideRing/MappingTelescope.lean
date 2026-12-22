module

public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Prime-Localized Rationals, Mapping Telescopes, and $p$-Adic Completion Non-Isomorphism

This module develops the algebraic and cardinality theory of prime-localized rational subrings
$\mathbb{Z}[1/p] \le \mathbb{Q}$, abelianized Burnside mapping telescopes of growing finite rank,
and Cantor's $p$-adic uncountability obstruction distinguishing countable extension completions from
uncountable $\mathrm{Ext}$-$p$ completions:

1. **Prime-localized rationals (`Rat.subringInvPrime`)**: the subring
   $\mathbb{Z}[1/p] \le \mathbb{Q}$ of rational numbers whose reduced denominator has no prime
   divisors other than $p$, its prime-power
   denominator presentation $q = a / p^k$ (`Rat.mem_subringInvPrime_iff_exists_div_pow`) and
   equivalence with `Subring.closure {(p : ℚ)⁻¹}` (`Rat.subringInvPrime_eq_closure`), countability,
   nontriviality, $p$-divisibility, torsion-freeness, and the stage-$k$ single-coordinate additive
   homomorphisms `Rat.singleCoordToInvPrime`.
2. **Mapping telescopes over $\mathbb{Z}[1/p]$ (`Finsupp.telescopeTransitionHom`,
   `Finsupp.telescopeStageToColimit`)**: single-step and multi-step transition homomorphisms
   $\phi_k : \mathbb{Z}^{\oplus I(k)} \to \mathbb{Z}^{\oplus I(k+1)}$ and
   $\phi_{k, m} : \mathbb{Z}^{\oplus I(k)} \to \mathbb{Z}^{\oplus I(m)}$ multiplying coordinates by
   powers of $p$, together with the stage-$k$ colimit embeddings
   $\Psi_k : \mathbb{Z}^{\oplus I(k)} \hookrightarrow \bigoplus_{n \in \mathbb{N}} \mathbb{Z}[1/p]$,
   transition compatibility, injectivity, and joint surjectivity for strictly increasing rank
   sequences $I : \mathbb{N} \to \mathbb{N}$.
3. **Cantor embedding into $\mathbb{Z}_p^\wedge$ and completion non-isomorphism
   (`PadicInt.ofBoolSeq`, `AddGroup.countable_of_exact_countable`,
   `PadicInt.isEmpty_addEquiv_completion_of_countable_base`)**: the injective Cantor map
   $(\mathbb{N} \to \mathrm{Bool}) \hookrightarrow \mathbb{Z}_p^\wedge$ via $p$-adic limits of
   binary partial sums, uncountability of $\mathbb{Z}_p^\wedge$,
   $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}_p^\wedge$, and $\mathbb{Z}_p^\wedge / \mathbb{Z}$,
   additive sections of surjections onto $\mathbb{Z}$, countability of middle terms and quotients in
   exact sequences of countable additive groups, and non-existence of bijections or additive
   isomorphisms between countable-base extension completions and groups containing
   $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}_p^\wedge$.

## Main declarations

- `Rat.subringInvPrime`, `Rat.mem_subringInvPrime_iff`,
  `Rat.mem_subringInvPrime_iff_exists_div_pow`,
  `Rat.subringInvPrime_eq_closure`: the subring $\mathbb{Z}[1/p] \le \mathbb{Q}$ and its denominator
  and subring-closure characterizations.
- `Rat.countable_subringInvPrime`, `Rat.nontrivial_subringInvPrime`,
  `Rat.exists_nsmul_eq_of_subringInvPrime`, `Rat.eq_zero_of_nsmul_eq_zero_subringInvPrime`,
  `Rat.singleCoordToInvPrime`: countability, nontriviality, $p$-divisibility, torsion-freeness, and
  stage-$k$ coordinate embeddings $\mathbb{Z} \to+ \mathbb{Z}[1/p]$.
- `Finsupp.telescopeTransitionHom`, `Finsupp.telescopeTransitionIter`,
  `Finsupp.telescopeStageToColimit`, `Finsupp.telescopeStageToColimit_comp_transition`,
  `Finsupp.telescopeStageToColimit_comp_iter`, `Finsupp.telescopeStageToColimit_injective`,
  `Finsupp.telescopeStageToColimit_surjective`: mapping telescope transitions and colimit
  identification with $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}[1/p]$.
- `PadicInt.boolPartialSum`, `PadicInt.ofBoolSeq`, `PadicInt.ofBoolSeq_injective`,
  `not_countable_nat_to_bool`, `PadicInt.not_countable`, `PadicInt.not_countable_finsupp`,
  `PadicInt.not_countable_quotient_int`: Cantor embedding and $p$-adic uncountability theorems.
- `AddCommGroup.exists_section_of_surjective_int`, `AddGroup.countable_of_exact_countable`,
  `AddGroup.countable_quotient_of_exact_countable`, `PadicInt.isEmpty_equiv_quotient_finsupp`,
  `PadicInt.isEmpty_addEquiv_quotient_finsupp`,
  `PadicInt.isEmpty_addEquiv_completion_of_countable_base`: splitting over $\mathbb{Z}$, exact
  countability, and completion non-isomorphism.
-/

@[expose] public section

/-! ### Prime-localized subring $\mathbb{Z}[1/p] \le \mathbb{Q}$ -/

namespace Rat

private lemma eq_pow_of_prime_dvd {n p : ℕ} (hn : n ≠ 0)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ = p) : ∃ k : ℕ, n = p ^ k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · exact ⟨0, by rw [hn1, pow_zero]⟩
    · obtain ⟨ℓ, hℓp, hℓd⟩ := Nat.exists_prime_and_dvd hn1
      have rfl_eq : ℓ = p := h ℓ hℓp hℓd
      subst rfl_eq
      rcases hℓd with ⟨m, rfl⟩
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
      have hmlt : m < ℓ * m := by
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hℓp.one_lt (Nat.pos_of_ne_zero hm0)
      obtain ⟨k, rfl⟩ := ih m hmlt hm0 fun q hqp hqd ↦ h q hqp (dvd_mul_of_dvd_right hqd ℓ)
      exact ⟨k + 1, (pow_succ' ℓ k).symm⟩

/-- Unfolding the carrier of `Rat.subringInvPrime`. -/
lemma subringInvPrime_def (p : ℕ) :
    (subringInvPrime p : Set ℚ) = {q : ℚ | ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q.den → ℓ = p} :=
  rfl

/-- A rational number `q` belongs to `Rat.subringInvPrime p` if and only if every prime dividing
its reduced denominator `q.den` equals `p`. -/
@[grind =]
lemma mem_subringInvPrime_iff {p : ℕ} {q : ℚ} :
    q ∈ subringInvPrime p ↔ ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ q.den → ℓ = p :=
  Iff.rfl

/-- For any prime $p$, a rational number $q \in \mathbb{Q}$ belongs to $\mathbb{Z}[1/p]$
(`Rat.subringInvPrime p`) if and only if $q = a / p^k$ for some $a \in \mathbb{Z}$ and
$k \in \mathbb{N}$. -/
theorem mem_subringInvPrime_iff_exists_div_pow {p : ℕ} (hp : p.Prime) {q : ℚ} :
    q ∈ subringInvPrime p ↔ ∃ a : ℤ, ∃ k : ℕ, q = (a : ℚ) / (p : ℚ) ^ k := by
  refine ⟨fun hq ↦ ?_, ?_⟩
  · obtain ⟨k, hk⟩ := eq_pow_of_prime_dvd q.den_nz hq
    refine ⟨q.num, k, ?_⟩
    conv_lhs => rw [← Rat.num_div_den q]
    rw [hk, Nat.cast_pow]
  · rintro ⟨a, k, rfl⟩ ℓ hℓ hd
    have hdiv : (a : ℚ) / (p : ℚ) ^ k = Rat.divInt a ((p ^ k : ℕ) : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, Nat.cast_pow]
    rw [hdiv] at hd
    have hd_pow : ℓ ∣ p ^ k := by
      exact_mod_cast (Int.natCast_dvd_natCast.mpr hd).trans (Rat.den_dvd a ((p ^ k : ℕ) : ℤ))
    exact ((hp.dvd_iff_eq hℓ.ne_one).mp (hℓ.dvd_of_dvd_pow hd_pow)).symm

/-- For any prime $p$, every fraction $a / p^k$ ($a \in \mathbb{Z}$, $k \in \mathbb{N}$) belongs to
$\mathbb{Z}[1/p]$. -/
lemma div_pow_mem_subringInvPrime {p : ℕ} (hp : p.Prime) (a : ℤ) (k : ℕ) :
    (a : ℚ) / (p : ℚ) ^ k ∈ subringInvPrime p :=
  (mem_subringInvPrime_iff_exists_div_pow hp).mpr ⟨a, k, rfl⟩

/-- For any prime $p$, `Rat.subringInvPrime p` coincides with the subring of $\mathbb{Q}$ generated
by $p^{-1}$. -/
theorem subringInvPrime_eq_closure {p : ℕ} (hp : p.Prime) :
    subringInvPrime p = Subring.closure {(p : ℚ)⁻¹} := by
  refine le_antisymm ?_ (Subring.closure_le.mpr ?_)
  · intro q hq
    obtain ⟨a, k, rfl⟩ := (mem_subringInvPrime_iff_exists_div_pow hp).mp hq
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem (intCast_mem _ a) (pow_mem (Subring.subset_closure (Set.mem_singleton _)) k)
  · rintro q hq
    rw [Set.mem_singleton_iff.mp hq, ← one_div, ← pow_one (p : ℚ), ← Int.cast_one]
    exact div_pow_mem_subringInvPrime hp 1 1

/-- The subring $\mathbb{Z}[1/p] \le \mathbb{Q}$ is countable for every $p \in \mathbb{N}$. -/
theorem countable_subringInvPrime (p : ℕ) : Countable (subringInvPrime p) :=
  inferInstance

/-- The subring $\mathbb{Z}[1/p] \le \mathbb{Q}$ is nontrivial ($0 \ne 1$) for every
$p \in \mathbb{N}$. -/
theorem nontrivial_subringInvPrime (p : ℕ) : Nontrivial (subringInvPrime p) :=
  inferInstance

/-- For any prime $p$, the additive group of $\mathbb{Z}[1/p]$ is $p$-divisible: for every
$x \in \mathbb{Z}[1/p]$, there exists $y \in \mathbb{Z}[1/p]$ such that $p \cdot y = x$. -/
theorem exists_nsmul_eq_of_subringInvPrime {p : ℕ} (hp : p.Prime) (x : subringInvPrime p) :
    ∃ y : subringInvPrime p, p • y = x := by
  obtain ⟨a, k, hx⟩ := (mem_subringInvPrime_iff_exists_div_pow hp).mp x.property
  refine ⟨⟨(a : ℚ) / (p : ℚ) ^ (k + 1), div_pow_mem_subringInvPrime hp a (k + 1)⟩, ?_⟩
  ext
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul]
  push_cast
  rw [pow_succ, ← div_div, mul_div_cancel₀ _ hpq, ← hx]

/-- The additive group of $\mathbb{Z}[1/p]$ is torsion-free: if $n \cdot x = 0$ with $n \neq 0$,
then $x = 0$. -/
theorem eq_zero_of_nsmul_eq_zero_subringInvPrime {p n : ℕ} (hn : n ≠ 0)
    {x : subringInvPrime p} (hx : n • x = 0) : x = 0 := by
  ext
  have hval : (n : ℚ) * (x : ℚ) = 0 := by
    simpa [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul] using congrArg Subtype.val hx
  exact (mul_eq_zero.mp hval).resolve_left (Nat.cast_ne_zero.mpr hn)

/-- Positive non-vacuity witness: $1/4 \in \mathbb{Z}[1/2]$. -/
theorem quarter_mem_subringInvPrime_two : (1 : ℚ) / 4 ∈ subringInvPrime 2 := by
  simpa using div_pow_mem_subringInvPrime Nat.prime_two 1 2

/-- Negative non-tautology witness: $1/3 \notin \mathbb{Z}[1/2]$. -/
theorem third_not_mem_subringInvPrime_two : (1 : ℚ) / 3 ∉ subringInvPrime 2 := by
  intro h
  obtain ⟨a, k, heq⟩ := (mem_subringInvPrime_iff_exists_div_pow Nat.prime_two).mp h
  have hpow : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hq : (2 : ℚ) ^ k = 3 * (a : ℚ) := by
    field_simp [hpow] at heq
    simpa using heq
  have hz : (2 : ℤ) ^ k = 3 * a := by exact_mod_cast hq
  have hdvd : (3 : ℕ) ∣ 2 ^ k := by
    have : (3 : ℤ) ∣ (2 : ℤ) ^ k := ⟨a, hz⟩
    exact_mod_cast this
  have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow hdvd
  omega

/-- The canonical stage-$k$ additive homomorphism $\iota_k : \mathbb{Z} \to+ \mathbb{Z}[1/p]$
sending $a \in \mathbb{Z}$ to $a / p^k \in \mathbb{Z}[1/p]$ for a prime $p$. -/
def singleCoordToInvPrime {p : ℕ} (hp : p.Prime) (k : ℕ) : ℤ →+ subringInvPrime p where
  toFun a := ⟨(a : ℚ) / (p : ℚ) ^ k, div_pow_mem_subringInvPrime hp a k⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; push_cast; ring

/-- Unfolding `Rat.singleCoordToInvPrime` on an integer `a`. -/
lemma singleCoordToInvPrime_def {p : ℕ} (hp : p.Prime) (k : ℕ) (a : ℤ) :
    singleCoordToInvPrime hp k a = ⟨(a : ℚ) / (p : ℚ) ^ k, div_pow_mem_subringInvPrime hp a k⟩ :=
  rfl

/-- Coercing `Rat.singleCoordToInvPrime hp k a` to `ℚ` yields `(a : ℚ) / (p : ℚ) ^ k`. -/
@[simp, grind =]
lemma singleCoordToInvPrime_apply_coe {p : ℕ} (hp : p.Prime) (k : ℕ) (a : ℤ) :
    (singleCoordToInvPrime hp k a : ℚ) = (a : ℚ) / (p : ℚ) ^ k :=
  rfl

/-- Compatibility of `Rat.singleCoordToInvPrime` with multiplication by $p$:
$\iota_{k+1}(p a) = \iota_k(a)$. -/
lemma singleCoordToInvPrime_mul_prime {p : ℕ} (hp : p.Prime) (k : ℕ) (a : ℤ) :
    singleCoordToInvPrime hp (k + 1) ((p : ℤ) * a) = singleCoordToInvPrime hp k a := by
  ext
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp only [singleCoordToInvPrime_apply_coe, Int.cast_mul, Int.cast_natCast, pow_succ']
  rw [mul_div_mul_left _ _ hpq]

/-- For $k \le m$, the stage-$m$ image of $p^{m - k} a$ equals the stage-$k$ image of $a$. -/
lemma singleCoordToInvPrime_pow_mul {p : ℕ} (hp : p.Prime) {k m : ℕ} (hkm : k ≤ m) (a : ℤ) :
    singleCoordToInvPrime hp m ((p : ℤ) ^ (m - k) * a) = singleCoordToInvPrime hp k a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  ext
  have hpq : (p : ℚ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hp.ne_zero)
  simp only [Nat.add_sub_cancel_left, singleCoordToInvPrime_apply_coe, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast]
  rw [add_comm k d, pow_add, mul_div_mul_left _ _ hpq]

/-- Each stage-$k$ homomorphism `Rat.singleCoordToInvPrime` is injective. -/
theorem singleCoordToInvPrime_injective {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Function.Injective (singleCoordToInvPrime hp k) := fun _ _ hab ↦
  Int.cast_injective
    ((div_left_inj₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero))).mp
      (congrArg Subtype.val hab))

/-- The family `Rat.singleCoordToInvPrime` ($k \in \mathbb{N}$) is jointly surjective onto
$\mathbb{Z}[1/p]$. -/
theorem singleCoordToInvPrime_surjective {p : ℕ} (hp : p.Prime) (x : subringInvPrime p) :
    ∃ k : ℕ, ∃ a : ℤ, singleCoordToInvPrime hp k a = x := by
  obtain ⟨a, k, hx⟩ := (mem_subringInvPrime_iff_exists_div_pow hp).mp x.property
  exact ⟨k, a, Subtype.ext hx.symm⟩

end Rat

/-! ### Mapping telescope transitions and colimit over $\mathbb{Z}[1/p]$ -/

namespace Finsupp

/-- Stage-$k$ mapping telescope transition homomorphism
$\phi_k : (\mathrm{Fin}(I(k)) \to_0 \mathbb{Z}) \to+ (\mathrm{Fin}(I(k + 1)) \to_0 \mathbb{Z})$
embedding the first $I(k)$ coordinates into $\mathrm{Fin}(I(k + 1))$ and multiplying each
coordinate by $p$. -/
noncomputable def telescopeTransitionHom (p : ℕ) (I : ℕ → ℕ) (hI : ∀ k, I k ≤ I (k + 1))
    (k : ℕ) : (Fin (I k) →₀ ℤ) →+ (Fin (I (k + 1)) →₀ ℤ) :=
  (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft (p : ℤ))).comp
    (Finsupp.mapDomain.addMonoidHom (Fin.castLE (hI k)))

/-- Unfolding `Finsupp.telescopeTransitionHom`. -/
lemma telescopeTransitionHom_def (p : ℕ) (I : ℕ → ℕ) (hI : ∀ k, I k ≤ I (k + 1)) (k : ℕ) :
    telescopeTransitionHom p I hI k =
      (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft (p : ℤ))).comp
        (Finsupp.mapDomain.addMonoidHom (Fin.castLE (hI k))) :=
  rfl

/-- Evaluating `Finsupp.telescopeTransitionHom` on a single-coordinate basis element multiplies its
value by `p` and embeds its coordinate via `Fin.castLE`. -/
@[simp, grind =]
lemma telescopeTransitionHom_single (p : ℕ) (I : ℕ → ℕ) (hI : ∀ k, I k ≤ I (k + 1))
    (k : ℕ) (i : Fin (I k)) (a : ℤ) :
    telescopeTransitionHom p I hI k (Finsupp.single i a) =
      Finsupp.single (Fin.castLE (hI k) i) ((p : ℤ) * a) := by
  simp [telescopeTransitionHom]

/-- Iterated mapping telescope transition homomorphism
$\phi_{k, m} : (\mathrm{Fin}(I(k)) \to_0 \mathbb{Z}) \to+ (\mathrm{Fin}(I(m)) \to_0 \mathbb{Z})$
multiplying each embedded coordinate by $p^{m - k}$. -/
noncomputable def telescopeTransitionIter (p : ℕ) (I : ℕ → ℕ) {k m : ℕ} (hIm : I k ≤ I m) :
    (Fin (I k) →₀ ℤ) →+ (Fin (I m) →₀ ℤ) :=
  (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft ((p : ℤ) ^ (m - k)))).comp
    (Finsupp.mapDomain.addMonoidHom (Fin.castLE hIm))

/-- Unfolding `Finsupp.telescopeTransitionIter`. -/
lemma telescopeTransitionIter_def (p : ℕ) (I : ℕ → ℕ) {k m : ℕ} (hIm : I k ≤ I m) :
    telescopeTransitionIter p I hIm =
      (Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft ((p : ℤ) ^ (m - k)))).comp
        (Finsupp.mapDomain.addMonoidHom (Fin.castLE hIm)) :=
  rfl

/-- Evaluating `Finsupp.telescopeTransitionIter` on a single-coordinate basis element multiplies
its value by `p ^ (m - k)` and embeds its coordinate via `Fin.castLE`. -/
@[simp, grind =]
lemma telescopeTransitionIter_single (p : ℕ) (I : ℕ → ℕ) {k m : ℕ} (hIm : I k ≤ I m)
    (i : Fin (I k)) (a : ℤ) :
    telescopeTransitionIter p I hIm (Finsupp.single i a) =
      Finsupp.single (Fin.castLE hIm i) ((p : ℤ) ^ (m - k) * a) := by
  simp [telescopeTransitionIter]

/-- Stage-$k$ colimit homomorphism
$\Psi_k : (\mathrm{Fin}(I(k)) \to_0 \mathbb{Z}) \to+ (\mathbb{N} \to_0 \mathbb{Z}[1/p])$ sending
$a$ in coordinate $i < I(k)$ to $a / p^k$ in coordinate $i \in \mathbb{N}$. -/
noncomputable def telescopeStageToColimit {p : ℕ} (hp : p.Prime) (I : ℕ → ℕ) (k : ℕ) :
    (Fin (I k) →₀ ℤ) →+ (ℕ →₀ Rat.subringInvPrime p) :=
  (Finsupp.mapRange.addMonoidHom (Rat.singleCoordToInvPrime hp k)).comp
    (Finsupp.mapDomain.addMonoidHom Fin.val)

/-- Unfolding `Finsupp.telescopeStageToColimit`. -/
lemma telescopeStageToColimit_def {p : ℕ} (hp : p.Prime) (I : ℕ → ℕ) (k : ℕ) :
    telescopeStageToColimit hp I k =
      (Finsupp.mapRange.addMonoidHom (Rat.singleCoordToInvPrime hp k)).comp
        (Finsupp.mapDomain.addMonoidHom Fin.val) :=
  rfl

/-- Evaluating `Finsupp.telescopeStageToColimit` on a single-coordinate basis element sends `(i, a)`
to coordinate `(i : ℕ)` with value `Rat.singleCoordToInvPrime hp k a`. -/
@[simp, grind =]
lemma telescopeStageToColimit_single {p : ℕ} (hp : p.Prime) (I : ℕ → ℕ) (k : ℕ)
    (i : Fin (I k)) (a : ℤ) :
    telescopeStageToColimit hp I k (Finsupp.single i a) =
      Finsupp.single (i : ℕ) (Rat.singleCoordToInvPrime hp k a) := by
  simp [telescopeStageToColimit]

/-- The stage-$k$ colimit homomorphisms commute with single-step transitions:
$\Psi_{k+1} \circ \phi_k = \Psi_k$. -/
theorem telescopeStageToColimit_comp_transition {p : ℕ} (hp : p.Prime) (I : ℕ → ℕ)
    (hI : ∀ k, I k ≤ I (k + 1)) (k : ℕ) (x : Fin (I k) →₀ ℤ) :
    telescopeStageToColimit hp I (k + 1) (telescopeTransitionHom p I hI k x) =
      telescopeStageToColimit hp I k x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single i a =>
    simp [telescopeTransitionHom_single, telescopeStageToColimit_single,
      Rat.singleCoordToInvPrime_mul_prime hp]

/-- The stage-$k$ colimit homomorphisms commute with iterated transitions:
$\Psi_m \circ \phi_{k, m} = \Psi_k$ for $k \le m$ with $I(k) \le I(m)$. -/
theorem telescopeStageToColimit_comp_iter {p : ℕ} (hp : p.Prime) (I : ℕ → ℕ) {k m : ℕ}
    (hkm : k ≤ m) (hIm : I k ≤ I m) (x : Fin (I k) →₀ ℤ) :
    telescopeStageToColimit hp I m (telescopeTransitionIter p I hIm x) =
      telescopeStageToColimit hp I k x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single i a =>
    simp [telescopeTransitionIter_single, telescopeStageToColimit_single,
      Rat.singleCoordToInvPrime_pow_mul hp hkm]

/-- Each stage-$k$ colimit homomorphism $\Psi_k$ is injective. -/
theorem telescopeStageToColimit_injective {p : ℕ} (hp : p.Prime) (I : ℕ → ℕ) (k : ℕ) :
    Function.Injective (telescopeStageToColimit hp I k) := fun _ _ hxy ↦
  Finsupp.mapDomain_injective Fin.val_injective
    (Finsupp.mapRange_injective (Rat.singleCoordToInvPrime hp k) (map_zero _)
      (Rat.singleCoordToInvPrime_injective hp k) hxy)

/-- When $I : \mathbb{N} \to \mathbb{N}$ is strictly increasing, the family
$(\Psi_k)_{k \in \mathbb{N}}$ is jointly surjective onto
$\bigoplus_{n \in \mathbb{N}} \mathbb{Z}[1/p]$. -/
theorem telescopeStageToColimit_surjective {p : ℕ} (hp : p.Prime) {I : ℕ → ℕ} (hI : StrictMono I)
    (y : ℕ →₀ Rat.subringInvPrime p) :
    ∃ k : ℕ, ∃ x : Fin (I k) →₀ ℤ, telescopeStageToColimit hp I k x = y := by
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, map_zero _⟩
  | add f g hf hg =>
    rcases hf with ⟨k₁, x₁, rfl⟩
    rcases hg with ⟨k₂, x₂, rfl⟩
    refine ⟨max k₁ k₂,
      telescopeTransitionIter p I (hI.monotone (le_max_left k₁ k₂)) x₁ +
        telescopeTransitionIter p I (hI.monotone (le_max_right k₁ k₂)) x₂, ?_⟩
    rw [map_add,
      telescopeStageToColimit_comp_iter hp I (le_max_left k₁ k₂)
        (hI.monotone (le_max_left k₁ k₂)),
      telescopeStageToColimit_comp_iter hp I (le_max_right k₁ k₂)
        (hI.monotone (le_max_right k₁ k₂))]
  | single n c =>
    obtain ⟨k₁, a, rfl⟩ := Rat.singleCoordToInvPrime_surjective hp c
    let k := max k₁ (n + 1)
    have hn : n < I k := lt_of_lt_of_le (Nat.lt_succ_self n)
      ((hI.id_le (n + 1)).trans (hI.monotone (le_max_right k₁ (n + 1))))
    exact ⟨k, Finsupp.single ⟨n, hn⟩ ((p : ℤ) ^ (k - k₁) * a), by
      rw [telescopeStageToColimit_single,
        Rat.singleCoordToInvPrime_pow_mul hp (le_max_left k₁ (n + 1))]⟩

end Finsupp

/-! ### Cantor embedding into $\mathbb{Z}_p^\wedge$ and completion non-isomorphism -/

/-- Cantor's diagonal theorem for binary sequences: `ℕ → Bool` is uncountable. -/
theorem not_countable_nat_to_bool : ¬ Countable (ℕ → Bool) := by
  intro hc
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun k ↦ !(g k k))
  have hnn : g n n = !(g n n) := congrFun hn n
  cases h : g n n <;> rw [h] at hnn <;> cases hnn

namespace AddCommGroup

/-- Every surjective additive homomorphism $\pi : E \to+ \mathbb{Z}$ from an abelian group $E$
admits an additive section $\sigma : \mathbb{Z} \to+ E$ with
$\pi \circ \sigma = \mathrm{id}_{\mathbb{Z}}$. -/
theorem exists_section_of_surjective_int {E : Type*} [AddCommGroup E] (π : E →+ ℤ)
    (hπ : Function.Surjective π) :
    ∃ σ : ℤ →+ E, π.comp σ = AddMonoidHom.id ℤ := by
  obtain ⟨e₁, he₁⟩ := hπ 1
  exact ⟨zmultiplesHom E e₁, by ext; simp [he₁]⟩

end AddCommGroup

namespace AddGroup

/-- If $H \xrightarrow{i} E \xrightarrow{q} Q$ are additive group homomorphisms satisfying
exactness $\ker(q) \subseteq \mathrm{range}(i)$ with $H$ and $Q$ countable, then $E$ is
countable. -/
theorem countable_of_exact_countable {H E Q : Type*} [AddGroup H] [AddGroup E] [AddGroup Q]
    [Countable H] [Countable Q] (i : H →+ E) (q : E →+ Q)
    (hexact : ∀ x : E, q x = 0 → x ∈ Set.range i) : Countable E := by
  let sec : Set.range q → E := fun y ↦ Classical.choose y.property
  have hsec : ∀ y : Set.range q, q (sec y) = y.val := fun y ↦ Classical.choose_spec y.property
  have hmem : ∀ x : E, x - sec ⟨q x, x, rfl⟩ ∈ Set.range i := fun x ↦
    hexact _ (by rw [map_sub, hsec ⟨q x, x, rfl⟩, sub_self])
  refine Function.Injective.countable (f := fun x : E ↦ (Classical.choose (hmem x), q x)) ?_
  intro x₁ x₂ hx
  have hq : q x₁ = q x₂ := congrArg Prod.snd hx
  have h1 : Classical.choose (hmem x₁) = Classical.choose (hmem x₂) := congrArg Prod.fst hx
  have hi₁ := Classical.choose_spec (hmem x₁)
  have hi₂ := Classical.choose_spec (hmem x₂)
  have hsec_eq : sec ⟨q x₁, x₁, rfl⟩ = sec ⟨q x₂, x₂, rfl⟩ := congrArg sec (Subtype.ext hq)
  exact sub_left_inj.mp (by rw [← hi₁, h1, hi₂, hsec_eq])

/-- If $H \xrightarrow{i} G \xrightarrow{q} Q$ satisfies $\ker(q) \subseteq \mathrm{range}(i)$
with $H$ and $Q$ countable, then for every subgroup $K \le G$ the quotient $G / K$ is countable. -/
theorem countable_quotient_of_exact_countable {H G Q : Type*} [AddGroup H]
    [AddGroup G] [AddGroup Q] [Countable H] [Countable Q]
    (i : H →+ G) (q : G →+ Q) (hexact : ∀ x : G, q x = 0 → x ∈ Set.range i)
    (K : AddSubgroup G) : Countable (G ⧸ K) :=
  @Quotient.countable G (countable_of_exact_countable i q hexact) (QuotientAddGroup.leftRel K)

end AddGroup

namespace PadicInt

/-- The $n$-th integer partial sum $s_n(b) = \sum_{i < n} \mathbf{1}_{b(i)} p^i \in \mathbb{Z}$ of
a binary sequence $b : \mathbb{N} \to \mathrm{Bool}$. -/
def boolPartialSum (p : ℕ) (b : ℕ → Bool) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range n, (if b i then (1 : ℤ) else 0) * (p : ℤ) ^ i

/-- Unfolding `PadicInt.boolPartialSum`. -/
lemma boolPartialSum_def (p : ℕ) (b : ℕ → Bool) (n : ℕ) :
    boolPartialSum p b n = ∑ i ∈ Finset.range n, (if b i then (1 : ℤ) else 0) * (p : ℤ) ^ i :=
  rfl

/-- The `0`-th partial sum `PadicInt.boolPartialSum p b 0` vanishes. -/
@[simp, grind =]
lemma boolPartialSum_zero (p : ℕ) (b : ℕ → Bool) :
    boolPartialSum p b 0 = 0 := by
  simp [boolPartialSum]

/-- Step recurrence for `PadicInt.boolPartialSum` at `n + 1`. -/
lemma boolPartialSum_succ (p : ℕ) (b : ℕ → Bool) (n : ℕ) :
    boolPartialSum p b (n + 1) =
      boolPartialSum p b n + (if b n then (1 : ℤ) else 0) * (p : ℤ) ^ n :=
  Finset.sum_range_succ _ n

/-- Successive binary partial sums satisfy $p^i \mid (s_{i+1}(b) - s_i(b))$. -/
lemma pow_dvd_boolPartialSum_sub (p : ℕ) (b : ℕ → Bool) (i : ℕ) :
    (p : ℤ) ^ i ∣ boolPartialSum p b (i + 1) - boolPartialSum p b i :=
  ⟨if b i then 1 else 0, by rw [boolPartialSum_succ, add_sub_cancel_left, mul_comm]⟩

/-- The Cantor map $\iota_p : (\mathbb{N} \to \mathrm{Bool}) \to \mathbb{Z}_p^\wedge$ sending a
binary sequence $b$ to the $p$-adic limit of `PadicInt.boolPartialSum p b`. -/
noncomputable def ofBoolSeq (p : ℕ) [Fact p.Prime] (b : ℕ → Bool) : ℤ_[p] :=
  PadicInt.ofIntSeq (boolPartialSum p b)
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (boolPartialSum p b) p
      (pow_dvd_boolPartialSum_sub p b))

/-- Unfolding `PadicInt.ofBoolSeq`. -/
lemma ofBoolSeq_def (p : ℕ) [Fact p.Prime] (b : ℕ → Bool) :
    ofBoolSeq p b =
      PadicInt.ofIntSeq (boolPartialSum p b)
        (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (boolPartialSum p b) p
          (pow_dvd_boolPartialSum_sub p b)) :=
  rfl

/-- Reducing `PadicInt.ofBoolSeq p b` modulo `p ^ n` recovers `PadicInt.boolPartialSum p b n`. -/
@[simp, grind =]
lemma toZModPow_ofBoolSeq (p : ℕ) [Fact p.Prime] (b : ℕ → Bool) (n : ℕ) :
    (ofBoolSeq p b).toZModPow n = (boolPartialSum p b n : ZMod (p ^ n)) :=
  PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (boolPartialSum p b) p
    (pow_dvd_boolPartialSum_sub p b) n

/-- For every prime $p$, the Cantor map `PadicInt.ofBoolSeq p` is injective. -/
theorem ofBoolSeq_injective (p : ℕ) [hp : Fact p.Prime] :
    Function.Injective (ofBoolSeq p) := by
  classical
  intro b₁ b₂ h
  by_contra hb
  have hne : ∃ n, b₁ n ≠ b₂ n := Function.ne_iff.mp hb
  let k := Nat.find hne
  have hk : b₁ k ≠ b₂ k := Nat.find_spec hne
  have hsum_eq : boolPartialSum p b₁ k = boolPartialSum p b₂ k :=
    Finset.sum_congr rfl fun i hi ↦ by rw [not_not.mp (Nat.find_min hne (Finset.mem_range.mp hi))]
  have hmod : (boolPartialSum p b₁ (k + 1) : ZMod (p ^ (k + 1))) =
      (boolPartialSum p b₂ (k + 1) : ZMod (p ^ (k + 1))) := by
    rw [← toZModPow_ofBoolSeq p b₁ (k + 1), ← toZModPow_ofBoolSeq p b₂ (k + 1), h]
  have hdvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣
      boolPartialSum p b₂ (k + 1) - boolPartialSum p b₁ (k + 1) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmod
  rw [boolPartialSum_succ, boolPartialSum_succ, hsum_eq, add_sub_add_left_eq_sub] at hdvd
  have hdvd_pow : (p : ℤ) ^ (k + 1) ∣ (p : ℤ) ^ k := by
    rcases Bool.eq_false_or_eq_true (b₁ k) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (b₂ k) with h2 | h2
    · exact (hk (h1.trans h2.symm)).elim
    · simpa [h1, h2] using hdvd
    · simpa [h1, h2] using dvd_neg.mpr hdvd
    · exact (hk (h1.trans h2.symm)).elim
  have hdvd_nat : p ^ (k + 1) ∣ p ^ k := by exact_mod_cast hdvd_pow
  exact not_lt_of_ge (Nat.le_of_dvd (pow_pos hp.out.pos k) hdvd_nat)
    (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self k))

/-- For every prime $p$, the ring of $p$-adic integers $\mathbb{Z}_p^\wedge$ (`ℤ_[p]`) is
uncountable. -/
theorem not_countable (p : ℕ) [Fact p.Prime] : ¬ Countable ℤ_[p] :=
  fun hc ↦ not_countable_nat_to_bool
    (@Function.Injective.countable _ _ hc _ (ofBoolSeq_injective p))

/-- For every prime $p$, the countable direct sum $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}_p^\wedge$
(`ℕ →₀ ℤ_[p]`) is uncountable. -/
theorem not_countable_finsupp (p : ℕ) [Fact p.Prime] : ¬ Countable (ℕ →₀ ℤ_[p]) :=
  fun hc ↦ PadicInt.not_countable p
    (@Function.Injective.countable _ _ hc _ (Finsupp.single_injective (0 : ℕ)))

/-- For every prime $p$, the quotient group $\mathbb{Z}_p^\wedge / \mathbb{Z}$
(`ℤ_[p] ⧸ AddSubgroup.zmultiples 1`) is uncountable. -/
theorem not_countable_quotient_int (p : ℕ) [Fact p.Prime] :
    ¬ Countable (ℤ_[p] ⧸ AddSubgroup.zmultiples (1 : ℤ_[p])) := by
  intro hq
  let K := AddSubgroup.zmultiples (1 : ℤ_[p])
  have hK_surj : Function.Surjective (fun n : ℤ ↦ (⟨n • (1 : ℤ_[p]),
      AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩⟩ : K)) := by
    rintro ⟨x, hx⟩
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    exact ⟨n, rfl⟩
  have hK_count : Countable K := Function.Surjective.countable hK_surj
  exact PadicInt.not_countable p
    (@AddGroup.countable_of_exact_countable K ℤ_[p] (ℤ_[p] ⧸ K) _ _ _ hK_count hq K.subtype
      (QuotientAddGroup.mk' K) fun x hx ↦ by
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at hx
        exact ⟨⟨x, hx⟩, rfl⟩)

/-- No bijection exists between a quotient $G / K$ of an extension of countable additive groups
and $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}_p^\wedge$. -/
theorem isEmpty_equiv_quotient_finsupp (p : ℕ) [Fact p.Prime]
    {H G Q : Type*} [AddGroup H] [AddGroup G] [AddGroup Q]
    [Countable H] [Countable Q] (i : H →+ G) (q : G →+ Q)
    (hexact : ∀ x : G, q x = 0 → x ∈ Set.range i) (K : AddSubgroup G) :
    IsEmpty ((G ⧸ K) ≃ (ℕ →₀ ℤ_[p])) :=
  ⟨fun e ↦ PadicInt.not_countable_finsupp p
    (@Function.Injective.countable _ _
      (AddGroup.countable_quotient_of_exact_countable i q hexact K) _ e.symm.injective)⟩

/-- No additive isomorphism exists between a quotient $G / K$ of an extension of countable abelian
groups and $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}_p^\wedge$. -/
theorem isEmpty_addEquiv_quotient_finsupp (p : ℕ) [Fact p.Prime]
    {H G Q : Type*} [AddGroup H] [AddCommGroup G] [AddGroup Q]
    [Countable H] [Countable Q] (i : H →+ G) (q : G →+ Q)
    (hexact : ∀ x : G, q x = 0 → x ∈ Set.range i) (K : AddSubgroup G) :
    IsEmpty ((G ⧸ K) ≃+ (ℕ →₀ ℤ_[p])) :=
  ⟨fun e ↦ (isEmpty_equiv_quotient_finsupp p i q hexact K).false e.toEquiv⟩

/-- Full completion non-isomorphism: if $G$ is an extension of countable $Q$ by countable $H$, $A$
is an extension of countable $F$ by $G / K$, and $B$ admits an injective map from
$\bigoplus_{n \in \mathbb{N}} \mathbb{Z}_p^\wedge$, then there is no additive isomorphism
$B \simeq+ A$. -/
theorem isEmpty_addEquiv_completion_of_countable_base (p : ℕ) [Fact p.Prime]
    {H G Q A B F : Type*} [AddGroup H] [AddCommGroup G] [AddGroup Q]
    [AddGroup A] [AddGroup B] [AddGroup F] [Countable H] [Countable Q] [Countable F]
    (i : H →+ G) (q : G →+ Q) (hexact : ∀ x : G, q x = 0 → x ∈ Set.range i)
    (K : AddSubgroup G) (iA : (G ⧸ K) →+ A) (pA : A →+ F)
    (hexactA : ∀ x : A, pA x = 0 → x ∈ Set.range iA)
    (iB : (ℕ →₀ ℤ_[p]) → B) (hiB : Function.Injective iB) : IsEmpty (B ≃+ A) := by
  refine ⟨fun φ ↦ ?_⟩
  have hcountKer : Countable (G ⧸ K) := AddGroup.countable_quotient_of_exact_countable i q hexact K
  have hcountA : Countable A :=
    @AddGroup.countable_of_exact_countable (G ⧸ K) A F _ _ _ hcountKer _ iA pA hexactA
  have hcountB : Countable B := @Function.Injective.countable _ _ hcountA _ φ.injective
  exact PadicInt.not_countable_finsupp p (@Function.Injective.countable _ _ hcountB _ hiB)

end PadicInt
