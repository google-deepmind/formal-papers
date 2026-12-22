module

public import PaperLib.GroupTheory.Torsion.JannsenSaitoDivisible
public import Mathlib.GroupTheory.DivisibleHull
public import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Essential Divisible Hulls and Prime-to-$p$ Torsion-Freeness

This module develops prime-to-$p$ torsion-freeness (`Group.IsPrimeToPTorsionFree`,
`AddGroup.IsPrimeToPTorsionFree`), essential group homomorphisms (`MonoidHom.IsEssential`,
`AddMonoidHom.IsEssential`), multiplicative divisibility (`CommGroup.IsDivisible`), and
universe-preserving essential divisible hulls (`AddCommGroup.EssentialDivisibleHull`,
`CommGroup.EssentialDivisibleHull`) built from `TauCeti.exists_isInjectiveEnvelope ℤ`.

Unlike `Mathlib.GroupTheory.DivisibleHull` (which localizes at `ℕ+` and kills torsion), the
essential divisible hull embeds any abelian group into a divisible abelian group in the same
universe while preserving prime element orders, prime-to-$p$ torsion-freeness, and torsion-freeness
across arbitrary Cartesian powers.

## Main declarations

- `Group.IsPrimeToPTorsionFree`, `AddGroup.IsPrimeToPTorsionFree`: prime-to-$p$ torsion-freeness,
  prime-order avoidance, `primeToPTorsion` triviality, and `Pi` permanence.
- `MonoidHom.IsEssential`, `AddMonoidHom.IsEssential`: essential extensions, `TauCeti.IsEssential`
  bridge, prime-order range absorption, and transfer of prime orders and torsion-freeness.
- `AddCommGroup.isDivisible_iff_moduleInjective`: equivalence of `IsDivisible` and
  `Module.Injective ℤ`.
- `AddCommGroup.EssentialDivisibleHull`, `AddCommGroup.toEssentialDivisibleHull`,
  `AddCommGroup.exists_addEquiv_essentialDivisibleHull`, `CommGroup.IsDivisible`,
  `CommGroup.EssentialDivisibleHull`, `CommGroup.toEssentialDivisibleHull`,
  `CommGroup.exists_mulEquiv_essentialDivisibleHull`: additive and multiplicative essential
  divisible hulls, uniqueness, and torsion invariants.
- `Group.exists_orderOf_fun_iff`, `AddCommGroup.exists_addOrderOf_fun_essentialDivisibleHull_iff`,
  `CommGroup.isPrimeToPTorsionFree_fun_essentialDivisibleHull_iff`: Cartesian-power invariants and
  `[Nontrivial]` witnesses on `ZMod 30` and `ZMod 2`.

## References

* Mikhail A. Mikheenko, *On $p$-nonsingular systems of equations over solvable groups*,
  arXiv:2309.09096 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open PaperLib.AddCommGroup PaperLib.AddSubgroup

/-! ### Prime-to-$p$ Torsion-Freeness -/
section PrimeToPTorsionFree
/-- A group $G$ is *$p'$-torsion-free* if every non-identity element has either infinite order
(`orderOf g = 0`) or order equal to a power of $p$. -/
@[to_additive
  /-- An additive group $G$ is *$p'$-torsion-free* if every nonzero element has either infinite
  additive order (`addOrderOf g = 0`) or additive order equal to a power of $p$. -/]
def Group.IsPrimeToPTorsionFree (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → orderOf g = 0 ∨ ∃ k : ℕ, orderOf g = p ^ k

/-- Definitional formula for `Group.IsPrimeToPTorsionFree`. -/
@[to_additive /-- Definitional formula for `AddGroup.IsPrimeToPTorsionFree`. -/]
lemma Group.isPrimeToPTorsionFree_def (p : ℕ) (G : Type*) [Group G] :
    Group.IsPrimeToPTorsionFree p G =
      (∀ g : G, g ≠ 1 → orderOf g = 0 ∨ ∃ k : ℕ, orderOf g = p ^ k) := rfl

/-- Characterization of `Group.IsPrimeToPTorsionFree p G`. -/
@[to_additive (attr := simp, grind =)
  /-- Characterization of `AddGroup.IsPrimeToPTorsionFree p G`. -/]
lemma Group.isPrimeToPTorsionFree_iff {p : ℕ} {G : Type*} [Group G] :
    Group.IsPrimeToPTorsionFree p G ↔
      ∀ g : G, g ≠ 1 → orderOf g = 0 ∨ ∃ k : ℕ, orderOf g = p ^ k := Iff.rfl

/-- Unconditional elementwise characterization of `Group.IsPrimeToPTorsionFree p G` (including the
identity element via `p ^ 0 = 1`). -/
@[to_additive
  /-- Unconditional elementwise characterization of `AddGroup.IsPrimeToPTorsionFree p G`. -/]
theorem Group.isPrimeToPTorsionFree_iff_forall {p : ℕ} {G : Type*} [Group G] :
    Group.IsPrimeToPTorsionFree p G ↔ ∀ g : G, orderOf g = 0 ∨ ∃ k : ℕ, orderOf g = p ^ k := by
  refine ⟨fun h g ↦ ?_, fun h g _ ↦ h g⟩
  by_cases hg : g = 1
  · exact Or.inr ⟨0, by rw [hg, orderOf_one, pow_zero]⟩
  · exact h g hg

/-- `Multiplicative A` is $p'$-torsion-free if and only if `A` is additively $p'$-torsion-free. -/
theorem Group.isPrimeToPTorsionFree_multiplicative_iff {p : ℕ} {A : Type*} [AddGroup A] :
    Group.IsPrimeToPTorsionFree p (Multiplicative A) ↔ AddGroup.IsPrimeToPTorsionFree p A := by
  rw [Group.isPrimeToPTorsionFree_iff, AddGroup.isPrimeToPTorsionFree_iff]
  refine ⟨fun h a ha ↦ ?_, fun h g hg ↦ ?_⟩
  · have h1 := h (Multiplicative.ofAdd a) (fun h1 ↦ ha (Multiplicative.ofAdd.injective h1))
    rwa [orderOf_ofAdd_eq_addOrderOf] at h1
  · have h0 := h (Multiplicative.toAdd g) (fun h0 ↦ hg (Multiplicative.toAdd.injective h0))
    rwa [← orderOf_ofAdd_eq_addOrderOf, ofAdd_toAdd] at h0

/-- `Additive G` is additively $p'$-torsion-free if and only if `G` is $p'$-torsion-free. -/
theorem AddGroup.isPrimeToPTorsionFree_additive_iff {p : ℕ} {G : Type*} [Group G] :
    AddGroup.IsPrimeToPTorsionFree p (Additive G) ↔ Group.IsPrimeToPTorsionFree p G := by
  rw [AddGroup.isPrimeToPTorsionFree_iff, Group.isPrimeToPTorsionFree_iff]
  refine ⟨fun h g hg ↦ ?_, fun h a ha ↦ ?_⟩
  · have h0 := h (Additive.ofMul g) (fun h0 ↦ hg (Additive.ofMul.injective h0))
    rwa [addOrderOf_ofMul_eq_orderOf] at h0
  · have h1 := h (Additive.toMul a) (fun h1 ↦ ha (Additive.toMul.injective h1))
    rwa [← addOrderOf_ofMul_eq_orderOf, ofMul_toMul] at h1

/-- Every subsingleton group is $p'$-torsion-free. -/
@[to_additive /-- Every subsingleton additive group is $p'$-torsion-free. -/]
theorem Group.IsPrimeToPTorsionFree.of_subsingleton (p : ℕ) (G : Type*) [Group G]
    [Subsingleton G] : Group.IsPrimeToPTorsionFree p G :=
  fun g hg ↦ (hg (Subsingleton.elim g 1)).elim

/-- Prime-to-$p$ torsion-freeness passes backward along injective group homomorphisms. -/
@[to_additive
  /-- Additive prime-to-$p$ torsion-freeness passes backward along injective additive
  homomorphisms. -/]
theorem Group.IsPrimeToPTorsionFree.of_injective {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hH : Group.IsPrimeToPTorsionFree p H) {f : G →* H} (hf : Function.Injective f) :
    Group.IsPrimeToPTorsionFree p G := fun g hg ↦ by
  have hfg : f g ≠ 1 := fun h1 ↦ hg (hf (h1.trans (map_one f).symm))
  simpa only [orderOf_injective f hf g] using hH (f g) hfg

/-- Every subgroup of a $p'$-torsion-free group is $p'$-torsion-free. -/
@[to_additive
  /-- Every additive subgroup of a $p'$-torsion-free additive group is $p'$-torsion-free. -/]
theorem Group.IsPrimeToPTorsionFree.subgroup {p : ℕ} {G : Type*} [Group G]
    (hG : Group.IsPrimeToPTorsionFree p G) (H : Subgroup G) :
    Group.IsPrimeToPTorsionFree p H :=
  hG.of_injective H.subtype_injective

/-- Multiplicative isomorphisms preserve and reflect $p'$-torsion-freeness. -/
@[to_additive /-- Additive isomorphisms preserve and reflect $p'$-torsion-freeness. -/]
theorem MulEquiv.isPrimeToPTorsionFree_iff {p : ℕ} {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) :
    Group.IsPrimeToPTorsionFree p G ↔ Group.IsPrimeToPTorsionFree p H :=
  ⟨fun hG ↦ hG.of_injective (f := e.symm.toMonoidHom) e.symm.injective,
    fun hH ↦ hH.of_injective (f := e.toMonoidHom) e.injective⟩

/-- Every torsion-free group is $p'$-torsion-free for all `p : ℕ`. -/
@[to_additive /-- Every torsion-free additive group is $p'$-torsion-free for all `p : ℕ`. -/]
theorem IsMulTorsionFree.isPrimeToPTorsionFree (p : ℕ) (G : Type*) [Group G]
    [IsMulTorsionFree G] : Group.IsPrimeToPTorsionFree p G := fun _ hg ↦
  Or.inl (orderOf_eq_zero (not_isOfFinOrder_of_isMulTorsionFree hg))

/-- For prime `p`, every `p`-group is $p'$-torsion-free. -/
@[to_additive /-- For prime `p`, every additive `p`-group is $p'$-torsion-free. -/]
theorem IsPGroup.isPrimeToPTorsionFree {p : ℕ} {G : Type*} [Group G] (hp : p.Prime)
    (hG : IsPGroup p G) : Group.IsPrimeToPTorsionFree p G := fun g _ ↦ by
  let _ : Fact p.Prime := ⟨hp⟩
  exact Or.inr (hG.exists_orderOf_eq_pow g)

/-- For prime `p`, a group is $p'$-torsion-free if and only if it contains no elements of prime
order `q ≠ p`. -/
@[to_additive
  /-- For prime `p`, an additive group is $p'$-torsion-free if and only if it contains no
  elements of prime additive order `q ≠ p`. -/]
theorem Group.isPrimeToPTorsionFree_iff_forall_orderOf_ne_prime {p : ℕ} (hp : p.Prime)
    (G : Type*) [Group G] :
    Group.IsPrimeToPTorsionFree p G ↔ ∀ q : ℕ, q.Prime → q ≠ p → ∀ g : G, orderOf g ≠ q := by
  refine ⟨fun hG q hq hqp g hgq ↦ ?_, fun hno g hg ↦ ?_⟩
  · have hg1 : g ≠ 1 := fun h1 ↦ hq.ne_one (by rw [← hgq, h1, orderOf_one])
    rcases hG g hg1 with h0 | ⟨k, hk⟩
    · exact hq.ne_zero (h0 ▸ hgq.symm)
    · rw [hgq] at hk
      exact hqp (((Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow (by rw [hk]))).resolve_left hq.ne_one)
  · by_cases h0 : orderOf g = 0
    · exact Or.inl h0
    · obtain ⟨k, c, hnd, hc_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.ne_one
      by_cases hc1 : c = 1
      · exact Or.inr ⟨k, by rw [hc_eq, hc1, mul_one]⟩
      · obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd hc1
        have hqp : q ≠ p := fun hpeq ↦ hnd (hpeq ▸ hqc)
        have hqg : q ∣ orderOf g := by rw [hc_eq]; exact dvd_mul_of_dvd_right hqc _
        exact (hno q hq hqp (g ^ (orderOf g / q)) (orderOf_pow_orderOf_div h0 hqg)).elim

/-- For prime `p` and a commutative group `G`, $p'$-torsion-freeness is equivalent to triviality
of `CommGroup.primeToPTorsion G p`. -/
@[to_additive
  /-- For prime `p` and an additive commutative group `A`, $p'$-torsion-freeness is equivalent to
  triviality of `AddCommGroup.primeToPTorsion A p`. -/]
theorem CommGroup.isPrimeToPTorsionFree_iff_primeToPTorsion_eq_bot {p : ℕ} (hp : p.Prime)
    (G : Type*) [CommGroup G] :
    Group.IsPrimeToPTorsionFree p G ↔ CommGroup.primeToPTorsion G p = ⊥ := by
  refine ⟨fun hG ↦ eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr ?_, fun hbot ↦ ?_⟩
  · rw [CommGroup.mem_primeToPTorsion_iff] at hg
    by_contra hg1
    rcases hG g hg1 with h0 | ⟨k, hk⟩
    · exact hg.1.orderOf_pos.ne' h0
    · rcases eq_or_ne k 0 with rfl | hk0
      · exact hg1 (orderOf_eq_one_iff.mp (by simpa using hk))
      · have hpd : p ∣ orderOf g := hk ▸ dvd_pow_self p hk0
        have h1 : p ∣ 1 := by simpa only [hg.2.gcd_eq_one] using Nat.dvd_gcd hpd dvd_rfl
        exact hp.not_dvd_one h1
  · rw [Group.isPrimeToPTorsionFree_iff_forall_orderOf_ne_prime hp G]
    intro q hq hqp g hgq
    have hmem : g ∈ CommGroup.primeToPTorsion G p := by
      rw [CommGroup.mem_primeToPTorsion_iff, hgq]
      exact ⟨orderOf_pos_iff.mp (hgq ▸ hq.pos), (Nat.coprime_primes hq hp).mpr hqp⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hq.ne_one (by rw [← hgq, hmem, orderOf_one])

/-- For prime `p`, an arbitrary dependent product `∀ i, G i` of $p'$-torsion-free groups is
$p'$-torsion-free. -/
@[to_additive
  /-- For prime `p`, an arbitrary dependent product `∀ i, G i` of $p'$-torsion-free additive
  groups is $p'$-torsion-free. -/]
theorem Group.IsPrimeToPTorsionFree.pi {p : ℕ} (hp : p.Prime) {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] (hG : ∀ i, Group.IsPrimeToPTorsionFree p (G i)) :
    Group.IsPrimeToPTorsionFree p (∀ i, G i) := by
  rw [Group.isPrimeToPTorsionFree_iff_forall_orderOf_ne_prime hp]
  intro q hq hqp f hfq
  have hf1 : f ≠ 1 := fun h1 ↦ hq.ne_one (by rw [← hfq, h1, orderOf_one])
  have hne : ∃ i : ι, f i ≠ 1 := by
    by_contra! h
    exact hf1 (funext h)
  obtain ⟨i, hi⟩ := hne
  rcases (Nat.dvd_prime hq).mp (hfq ▸ orderOf_apply_dvd_orderOf i) with h1 | hq'
  · exact hi (orderOf_eq_one_iff.mp h1)
  · exact (Group.isPrimeToPTorsionFree_iff_forall_orderOf_ne_prime hp (G i)).mp (hG i)
      q hq hqp (f i) hq'

/-- For prime `p` and `[Nonempty ι]`, `ι → G` is $p'$-torsion-free if and only if `G` is
$p'$-torsion-free. -/
@[to_additive
  /-- For prime `p` and `[Nonempty ι]`, `ι → G` is additively $p'$-torsion-free if and only if
  `G` is additively $p'$-torsion-free. -/]
theorem Group.isPrimeToPTorsionFree_fun_iff {p : ℕ} (hp : p.Prime) {ι : Type*} [Nonempty ι]
    {G : Type*} [Group G] :
    Group.IsPrimeToPTorsionFree p (ι → G) ↔ Group.IsPrimeToPTorsionFree p G := by
  refine ⟨fun hpi ↦ ?_, fun hG ↦ Group.IsPrimeToPTorsionFree.pi hp fun _ ↦ hG⟩
  let diag : G →* (ι → G) := { toFun := fun g _ ↦ g, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  exact hpi.of_injective (f := diag) fun _ _ hab ↦
    congrArg (fun f : ι → G ↦ f (Classical.arbitrary ι)) hab

@[to_additive]
private lemma eq_one_of_orderOf_dvd_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p)
    {K : Type*} [Group K] (hK : Group.IsPrimeToPTorsionFree p K) {x : K} (hd : orderOf x ∣ q) :
    x = 1 :=
  ((Nat.dvd_prime hq).mp hd).elim orderOf_eq_one_iff.mp
    fun hx ↦ ((Group.isPrimeToPTorsionFree_iff_forall_orderOf_ne_prime hp K).mp hK
      q hq hqp x hx).elim

/-- For prime `p`, a binary product `G × H` is $p'$-torsion-free if and only if both factors are
$p'$-torsion-free. -/
@[to_additive
  /-- For prime `p`, a binary product `G × H` is additively $p'$-torsion-free if and only if both
  factors are additively $p'$-torsion-free. -/]
theorem Group.isPrimeToPTorsionFree_prod_iff {p : ℕ} (hp : p.Prime) {G H : Type*} [Group G]
    [Group H] :
    Group.IsPrimeToPTorsionFree p (G × H) ↔
      Group.IsPrimeToPTorsionFree p G ∧ Group.IsPrimeToPTorsionFree p H := by
  refine ⟨fun h ↦ ⟨h.of_injective (f := MonoidHom.inl G H) (fun _ _ h0 ↦ congrArg Prod.fst h0),
      h.of_injective (f := MonoidHom.inr G H) (fun _ _ h0 ↦ congrArg Prod.snd h0)⟩,
    fun ⟨hG, hH⟩ ↦ ?_⟩
  rw [Group.isPrimeToPTorsionFree_iff_forall_orderOf_ne_prime hp]
  rintro q hq hqp ⟨g, h⟩ hord
  rw [Prod.orderOf_mk] at hord
  have hg1 := eq_one_of_orderOf_dvd_prime hp hq hqp hG (hord ▸ Nat.dvd_lcm_left _ _)
  have hh1 := eq_one_of_orderOf_dvd_prime hp hq hqp hH (hord ▸ Nat.dvd_lcm_right _ _)
  exact hq.ne_one (by simp [← hord, hg1, hh1])

/-- For prime `p`, the binary product `G × H` of $p'$-torsion-free groups is $p'$-torsion-free. -/
@[to_additive
  /-- For prime `p`, the binary product `G × H` of $p'$-torsion-free additive groups is
  $p'$-torsion-free. -/]
theorem Group.IsPrimeToPTorsionFree.prod {p : ℕ} (hp : p.Prime) {G H : Type*} [Group G] [Group H]
    (hG : Group.IsPrimeToPTorsionFree p G) (hH : Group.IsPrimeToPTorsionFree p H) :
    Group.IsPrimeToPTorsionFree p (G × H) :=
  (Group.isPrimeToPTorsionFree_prod_iff hp).mpr ⟨hG, hH⟩
end PrimeToPTorsionFree

/-! ### Essential Group Homomorphisms and Prime-Order Transfer -/

section EssentialGroupHom

/-- A group homomorphism `f : A →* B` is *essential* if it is injective and every subgroup of `B`
meeting `f.range` trivially is `⊥`. -/
@[to_additive
  /-- An additive group homomorphism `f : A →+ B` is *essential* if it is injective and every
  additive subgroup of `B` meeting `f.range` trivially is `⊥`. -/]
def MonoidHom.IsEssential {A B : Type*} [Group A] [Group B] (f : A →* B) : Prop :=
  Function.Injective f ∧ ∀ K : Subgroup B, K ⊓ f.range = ⊥ → K = ⊥

/-- Definitional formula for `MonoidHom.IsEssential`. -/
@[to_additive /-- Definitional formula for `AddMonoidHom.IsEssential`. -/]
lemma MonoidHom.isEssential_def {A B : Type*} [Group A] [Group B] (f : A →* B) :
    f.IsEssential = (Function.Injective f ∧ ∀ K : Subgroup B, K ⊓ f.range = ⊥ → K = ⊥) := rfl

/-- Characterization of `MonoidHom.IsEssential f`. -/
@[to_additive (attr := simp, grind =) /-- Characterization of `AddMonoidHom.IsEssential f`. -/]
lemma MonoidHom.isEssential_iff {A B : Type*} [Group A] [Group B] {f : A →* B} :
    f.IsEssential ↔ Function.Injective f ∧ ∀ K : Subgroup B, K ⊓ f.range = ⊥ → K = ⊥ := Iff.rfl

/-- An essential group homomorphism is injective. -/
@[to_additive /-- An essential additive group homomorphism is injective. -/]
theorem MonoidHom.IsEssential.injective {A B : Type*} [Group A] [Group B] {f : A →* B}
    (hf : f.IsEssential) : Function.Injective f := hf.1

/-- Any subgroup meeting the range of an essential homomorphism trivially is `⊥`. -/
@[to_additive
  /-- Any additive subgroup meeting the range of an essential additive homomorphism trivially is
  `⊥`. -/]
theorem MonoidHom.IsEssential.eq_bot_of_inf_range {A B : Type*} [Group A] [Group B] {f : A →* B}
    (hf : f.IsEssential) {K : Subgroup B} (hK : K ⊓ f.range = ⊥) : K = ⊥ := hf.2 K hK

/-- Pointwise characterization of essential group homomorphisms via positive powers. -/
@[to_additive
  /-- Pointwise characterization of essential additive group homomorphisms via positive integer
  multiples. -/]
theorem MonoidHom.isEssential_iff_forall_exists_pow {A B : Type*} [Group A] [Group B]
    {f : A →* B} :
    f.IsEssential ↔
      Function.Injective f ∧ ∀ b : B, b ≠ 1 → ∃ n : ℕ, 0 < n ∧ b ^ n ∈ f.range ∧ b ^ n ≠ 1 := by
  refine ⟨fun hf ↦ ⟨hf.1, fun b hb ↦ ?_⟩, fun ⟨hinj, hpow⟩ ↦ ⟨hinj, fun K hK ↦ ?_⟩⟩
  · have hzne : Subgroup.zpowers b ≠ ⊥ :=
      fun hbot ↦ hb (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers b))
    have hinf : Subgroup.zpowers b ⊓ f.range ≠ ⊥ := fun hbot ↦ hzne (hf.2 _ hbot)
    obtain ⟨y, hy, hy1⟩ := (Subgroup.bot_or_exists_ne_one _).resolve_left hinf
    obtain ⟨k, hkb⟩ := Subgroup.mem_zpowers_iff.mp hy.1
    subst hkb
    have hk0 : k ≠ 0 := fun h0 ↦ hy1 (by simp [h0])
    refine ⟨k.natAbs, Int.natAbs_pos.mpr hk0, ?_, ?_⟩
    · rcases Int.natAbs_eq k with hpos | hneg
      · rw [← zpow_natCast, ← hpos]; exact hy.2
      · rw [← zpow_natCast, show (k.natAbs : ℤ) = -k from by omega, zpow_neg]
        exact f.range.inv_mem hy.2
    · rcases Int.natAbs_eq k with hpos | hneg
      · exact fun h1 ↦ hy1 (by rwa [← zpow_natCast, ← hpos] at h1)
      · exact fun h1 ↦ hy1 (by rwa [← zpow_natCast, show (k.natAbs : ℤ) = -k from by omega,
          zpow_neg, inv_eq_one] at h1)
  · refine eq_bot_iff.mpr fun b hbK ↦ Subgroup.mem_bot.mpr ?_
    by_contra hb1
    obtain ⟨n, _, hnr, hn1⟩ := hpow b hb1
    exact hn1 (Subgroup.mem_bot.mp (hK ▸ ⟨K.pow_mem hbK n, hnr⟩))

/-- Every non-identity element of the codomain of an essential homomorphism has a non-identity
integer power in the range. -/
@[to_additive
  /-- Every nonzero element of the codomain of an essential additive homomorphism has a nonzero
  integer multiple in the range. -/]
theorem MonoidHom.IsEssential.exists_zpow_mem_range_of_ne_one {A B : Type*} [Group A] [Group B]
    {f : A →* B} (hf : f.IsEssential) {b : B} (hb : b ≠ 1) :
    ∃ k : ℤ, b ^ k ∈ f.range ∧ b ^ k ≠ 1 := by
  obtain ⟨n, _, hnr, hn1⟩ := (MonoidHom.isEssential_iff_forall_exists_pow.mp hf).2 b hb
  exact ⟨n, by simpa using hnr, by simpa using hn1⟩

/-- The composite of two essential group homomorphisms is essential. -/
@[to_additive /-- The composite of two essential additive group homomorphisms is essential. -/]
theorem MonoidHom.IsEssential.comp {A B C : Type*} [Group A] [Group B] [Group C]
    {f : A →* B} {g : B →* C} (hf : f.IsEssential) (hg : g.IsEssential) :
    (g.comp f).IsEssential := by
  refine ⟨hg.1.comp hf.1, fun K hK ↦ ?_⟩
  have hcomap : K.comap g = ⊥ := hf.2 (K.comap g) (eq_bot_iff.mpr fun b hb ↦
    Subgroup.mem_bot.mpr (let ⟨a, ha⟩ := hb.2; ha ▸ hg.1 ((Subgroup.mem_bot.mp (hK ▸
      ⟨ha ▸ hb.1, ⟨a, rfl⟩⟩)).trans (map_one g).symm)))
  refine hg.2 K (eq_bot_iff.mpr fun c hc ↦ Subgroup.mem_bot.mpr ?_)
  obtain ⟨b, rfl⟩ := hc.2
  have hb0 : b = 1 := Subgroup.mem_bot.mp (hcomap ▸ hc.1)
  rw [hb0, map_one]

/-- Every group isomorphism is essential. -/
@[to_additive /-- Every additive group isomorphism is essential. -/]
theorem MulEquiv.isEssential {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    e.toMonoidHom.IsEssential :=
  ⟨e.injective, fun K hK ↦ by
    have hr : e.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr e.surjective
    simpa [hr] using hK⟩

/-- The inclusion of a subgroup `H` is essential iff every subgroup meeting `H` trivially is `⊥`. -/
@[to_additive
  /-- The inclusion of an additive subgroup `H` is essential iff every additive subgroup meeting
  `H` trivially is `⊥`. -/]
theorem Subgroup.subtype_isEssential_iff {G : Type*} [Group G] (H : Subgroup G) :
    H.subtype.IsEssential ↔ ∀ K : Subgroup G, K ⊓ H = ⊥ → K = ⊥ := by
  rw [MonoidHom.isEssential_iff, Subgroup.range_subtype]
  exact and_iff_right H.subtype_injective

/-- An additive homomorphism `f : Additive A →+ B` is essential if and only if
`f.toMultiplicativeRight : A →* Multiplicative B` is essential. -/
theorem MonoidHom.isEssential_toMultiplicativeRight_iff {A B : Type*} [Group A] [AddGroup B]
    (f : Additive A →+ B) :
    f.toMultiplicativeRight.IsEssential ↔ f.IsEssential := by
  rw [MonoidHom.isEssential_iff_forall_exists_pow, AddMonoidHom.isEssential_iff_forall_exists_nsmul]
  refine and_congr
    ⟨fun h x y hxy ↦ Additive.toMul.injective (h (congrArg Multiplicative.ofAdd hxy)),
     fun h x y hxy ↦ Additive.ofMul.injective (h (Multiplicative.ofAdd.injective hxy))⟩
    ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
  · obtain ⟨n, hn, ⟨a, ha⟩, hn1⟩ :=
      h (Multiplicative.ofAdd b) (fun h1 ↦ hb (Multiplicative.ofAdd.injective h1))
    exact ⟨n, hn, ⟨Additive.ofMul a, Multiplicative.ofAdd.injective (by simpa [← ofAdd_nsmul]
      using ha)⟩, fun h0 ↦ hn1 (congrArg Multiplicative.ofAdd h0)⟩
  · obtain ⟨n, hn, ⟨a, ha⟩, hn1⟩ :=
      h (Multiplicative.toAdd b) (fun h0 ↦ hb (Multiplicative.toAdd.injective h0))
    exact ⟨n, hn, ⟨Additive.toMul a, Multiplicative.toAdd.injective (by simpa [← ofAdd_nsmul]
      using ha)⟩, fun h1 ↦ hn1 (by simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd h1)⟩

/-- A multiplicative homomorphism `f : A →* B` is essential if and only if
`f.toAdditive : Additive A →+ Additive B` is essential. -/
theorem MonoidHom.isEssential_toAdditive_iff {A B : Type*} [Group A] [Group B] (f : A →* B) :
    f.toAdditive.IsEssential ↔ f.IsEssential := by
  rw [MonoidHom.isEssential_iff_forall_exists_pow, AddMonoidHom.isEssential_iff_forall_exists_nsmul]
  rfl

/-- For additive commutative groups, `f : A →+ B` is essential if and only if `f` is injective
and `LinearMap.range f.toIntLinearMap` is an essential `ℤ`-submodule (`TauCeti.IsEssential`). -/
theorem AddMonoidHom.isEssential_iff_isEssential_range_toIntLinearMap {A B : Type*}
    [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    f.IsEssential ↔
      Function.Injective f ∧ TauCeti.IsEssential (LinearMap.range f.toIntLinearMap) := by
  rw [AddMonoidHom.isEssential_iff_forall_exists_nsmul,
    TauCeti.isEssential_iff_forall_exists_smul]
  refine and_congr_right fun _ ↦ ⟨fun h b hb ↦ ?_, fun h b hb ↦ ?_⟩
  · obtain ⟨n, _, ⟨a, ha⟩, hn0⟩ := h b hb
    exact ⟨(n : ℤ), ⟨a, by simpa [natCast_zsmul] using ha⟩, by simpa [natCast_zsmul] using hn0⟩
  · obtain ⟨k, ⟨a, ha⟩, hk0⟩ := h b hb
    have hfa : f a = k • b := ha
    refine ⟨k.natAbs, Int.natAbs_pos.mpr (fun h0 ↦ hk0 (by simp [h0])), ?_, ?_⟩
    · rcases Int.natAbs_eq k with hpos | hneg
      · exact ⟨a, by rw [← natCast_zsmul, ← hpos, hfa]⟩
      · exact ⟨-a, by rw [map_neg, hfa, ← neg_smul,
          ← show (k.natAbs : ℤ) = -k from by omega, natCast_zsmul]⟩
    · rcases Int.natAbs_eq k with hpos | hneg
      · exact fun h0 ↦ hk0 (by rwa [← natCast_zsmul, ← hpos] at h0)
      · exact fun h0 ↦ hk0 (by rw [hneg, neg_smul, natCast_zsmul, h0, neg_zero])

/-- The underlying additive homomorphism of a `ℤ`-injective envelope is essential. -/
theorem TauCeti.IsInjectiveEnvelope.isEssential_toAddMonoidHom {A Q : Type*} [AddCommGroup A]
    [AddCommGroup Q] {f : A →ₗ[ℤ] Q} (hf : TauCeti.IsInjectiveEnvelope f) :
    f.toAddMonoidHom.IsEssential :=
  (AddMonoidHom.isEssential_iff_isEssential_range_toIntLinearMap f.toAddMonoidHom).mpr
    ⟨hf.injective, hf.isEssential_range⟩

/-- **Key prime-order absorption lemma**: if `f : A →* B` is essential, `p` is prime, and `b : B`
satisfies `b ^ p = 1`, then `b ∈ f.range`. -/
@[to_additive AddMonoidHom.IsEssential.mem_range_of_prime_nsmul_eq_zero
  /-- **Key prime-order absorption lemma**: if `f : A →+ B` is essential, `p` is prime, and
  `b : B` satisfies `p • b = 0`, then `b ∈ f.range`. -/]
theorem MonoidHom.IsEssential.mem_range_of_pow_prime_eq_one {A B : Type*} [Group A] [Group B]
    {f : A →* B} (hf : f.IsEssential) {p : ℕ} (hp : p.Prime) {b : B} (hb : b ^ p = 1) :
    b ∈ f.range := by
  by_cases hb1 : b = 1
  · exact hb1 ▸ f.range.one_mem
  · obtain ⟨k, hkr, hk1⟩ := hf.exists_zpow_mem_range_of_ne_one hb1
    have hnd : ¬ ((p : ℤ) ∣ k) := fun ⟨m, hm⟩ ↦
      hk1 (by rw [hm, zpow_mul, zpow_natCast, hb, one_zpow])
    have hgcd : Int.gcd (p : ℤ) k = 1 :=
      (hp.coprime_iff_not_dvd.mpr (fun hd ↦ hnd (Int.ofNat_dvd_left.mpr hd))).gcd_eq_one
    have hbez : (1 : ℤ) = (p : ℤ) * Int.gcdA (p : ℤ) k + k * Int.gcdB (p : ℤ) k := by
      have h := Int.gcd_eq_gcd_ab (p : ℤ) k; rwa [hgcd, Int.ofNat_one] at h
    have hpow : b = (b ^ k) ^ Int.gcdB (p : ℤ) k := by
      conv_lhs => rw [← zpow_one b, hbez, zpow_add, zpow_mul, zpow_natCast, hb, one_zpow,
        one_mul, zpow_mul]
    exact hpow ▸ f.range.zpow_mem hkr _

/-- An essential group homomorphism preserves and reflects the existence of elements of prime
order `p`. -/
@[to_additive
  /-- An essential additive group homomorphism preserves and reflects the existence of elements
  of prime additive order `p`. -/]
theorem MonoidHom.IsEssential.exists_orderOf_eq_prime_iff {A B : Type*} [Group A] [Group B]
    {f : A →* B} (hf : f.IsEssential) {p : ℕ} (hp : p.Prime) :
    (∃ b : B, orderOf b = p) ↔ ∃ a : A, orderOf a = p := by
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨a, ha⟩ ↦
    ⟨f a, (orderOf_injective f hf.injective a).trans ha⟩⟩
  obtain ⟨a, rfl⟩ := hf.mem_range_of_pow_prime_eq_one hp (hb ▸ pow_orderOf_eq_one b)
  exact ⟨a, (orderOf_injective f hf.injective a).symm.trans hb⟩

/-- For prime `p`, an essential group homomorphism `f : A →* B` preserves and reflects
$p'$-torsion-freeness. -/
@[to_additive
  /-- For prime `p`, an essential additive group homomorphism `f : A →+ B` preserves and reflects
  $p'$-torsion-freeness. -/]
theorem MonoidHom.IsEssential.isPrimeToPTorsionFree_iff {A B : Type*} [Group A] [Group B]
    {f : A →* B} (hf : f.IsEssential) {p : ℕ} (hp : p.Prime) :
    Group.IsPrimeToPTorsionFree p B ↔ Group.IsPrimeToPTorsionFree p A := by
  simp only [Group.isPrimeToPTorsionFree_iff_forall_orderOf_ne_prime hp]
  refine ⟨fun hB q hq hqp a ha ↦ hB q hq hqp (f a) ((orderOf_injective f hf.injective a).trans ha),
    fun hA q hq hqp b hb ↦ ?_⟩
  obtain ⟨a, ha⟩ := (hf.exists_orderOf_eq_prime_iff hq).mp ⟨b, hb⟩
  exact hA q hq hqp a ha

/-- An essential group homomorphism preserves and reflects torsion-freeness. -/
@[to_additive
  /-- An essential additive group homomorphism preserves and reflects additive
  torsion-freeness. -/]
theorem MonoidHom.IsEssential.isMulTorsionFree_iff {A B : Type*} [Group A] [Group B]
    {f : A →* B} (hf : f.IsEssential) :
    IsMulTorsionFree B ↔ IsMulTorsionFree A := by
  refine ⟨fun _ ↦ hf.injective.isMulTorsionFree f, fun _ ↦
    IsMulTorsionFree.of_not_isOfFinOrder fun b hb1 hbfin ↦ ?_⟩
  obtain ⟨n, _, ⟨a, ha⟩, hn1⟩ := (MonoidHom.isEssential_iff_forall_exists_pow.mp hf).2 b hb1
  have ha1 : a ≠ 1 := fun h1 ↦ hn1 (by rw [← ha, h1, map_one])
  have hafin : IsOfFinOrder a := (hf.injective.isOfFinOrder_iff (f := f)).mp (ha ▸ hbfin.pow)
  exact not_isOfFinOrder_of_isMulTorsionFree ha1 hafin
end EssentialGroupHom

/-! ### Injective $\mathbb{Z}$-Modules and Additive Essential Divisible Hulls -/
section AdditiveEssentialDivisibleHull
universe u v
/-- Every injective `ℤ`-module is a divisible additive commutative group. -/
theorem AddCommGroup.isDivisible_of_moduleInjective (Q : Type u) [AddCommGroup Q]
    [inj : Module.Injective ℤ Q] : PaperLib.AddCommGroup.IsDivisible Q where
  exists_nsmul_eq x n hn := by
    let I : Ideal ℤ := Ideal.span {(n : ℤ)}
    let m : ℤ →ₗ[ℤ] ℤ := LinearMap.toSpanSingleton ℤ ℤ (n : ℤ)
    have hm_inj : Function.Injective m := fun a b hab ↦
      mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn.ne') (by simpa [m] using hab)
    have hm_range : LinearMap.range m = I := by
      ext k; simp only [LinearMap.mem_range, m, LinearMap.toSpanSingleton_apply, smul_eq_mul,
        I, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left, eq_comm]
    let e : ℤ ≃ₗ[ℤ] I := (LinearEquiv.ofInjective m hm_inj).trans (LinearEquiv.ofEq _ _ hm_range)
    obtain ⟨g', hg'⟩ := (Module.Baer.of_injective inj) I
      ((LinearMap.toSpanSingleton ℤ Q x).comp e.symm.toLinearMap)
    refine ⟨g' 1, ?_⟩
    have hn_mem : (n : ℤ) ∈ I := Ideal.subset_span rfl
    have he1 : e 1 = ⟨(n : ℤ), hn_mem⟩ := Subtype.ext (by simp [e, m])
    calc n • g' 1 = (n : ℤ) • g' 1 := (natCast_zsmul (g' 1) n).symm
      _ = g' (n : ℤ) := by rw [← g'.map_smul (n : ℤ) 1, smul_eq_mul, mul_one]
      _ = x := by rw [hg' (n : ℤ) hn_mem, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          ← he1, e.symm_apply_apply, LinearMap.toSpanSingleton_apply_one]

/-- Every divisible additive commutative group is an injective `ℤ`-module. -/
theorem PaperLib.AddCommGroup.IsDivisible.moduleInjective (Q : Type u) [AddCommGroup Q]
    [PaperLib.AddCommGroup.IsDivisible Q] : Module.Injective ℤ Q :=
  (PaperLib.AddCommGroup.IsDivisible.baer_int Q).injective

/-- An additive commutative group is divisible if and only if it is injective as a `ℤ`-module. -/
theorem AddCommGroup.isDivisible_iff_moduleInjective (Q : Type u) [AddCommGroup Q] :
    PaperLib.AddCommGroup.IsDivisible Q ↔ Module.Injective ℤ Q :=
  ⟨fun _ ↦ PaperLib.AddCommGroup.IsDivisible.moduleInjective Q,
    fun _ ↦ AddCommGroup.isDivisible_of_moduleInjective Q⟩
namespace AddCommGroup
/-- Existence of a `ℤ`-injective envelope in the same universe using the canonical
`AddCommGroup.toIntModule` structure. -/
theorem exists_intInjectiveEnvelope (A : Type u) [AddCommGroup A] :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (i : A →+ Q),
      TauCeti.IsInjectiveEnvelope i.toIntLinearMap := by
  obtain ⟨Q, hAdd, hMod, i, hEnv⟩ := TauCeti.exists_isInjectiveEnvelope ℤ A
  obtain rfl : hMod = AddCommGroup.toIntModule Q := Subsingleton.elim _ _
  exact ⟨Q, hAdd, i.toAddMonoidHom, hEnv⟩

/-- Canonical essential divisible hull of an additive commutative group `A`, constructed in the
same universe via `TauCeti.exists_isInjectiveEnvelope ℤ A`. -/
noncomputable def EssentialDivisibleHull (A : Type u) [AddCommGroup A] : Type u :=
  (exists_intInjectiveEnvelope A).choose

/-- Additive commutative group structure on `AddCommGroup.EssentialDivisibleHull A`. -/
noncomputable instance instAddCommGroupEssentialDivisibleHull (A : Type u) [AddCommGroup A] :
    AddCommGroup (EssentialDivisibleHull A) :=
  (exists_intInjectiveEnvelope A).choose_spec.choose

/-- Canonical embedding of `A` into its essential divisible hull `EssentialDivisibleHull A`. -/
noncomputable def toEssentialDivisibleHull (A : Type u) [AddCommGroup A] :
    A →+ EssentialDivisibleHull A :=
  (exists_intInjectiveEnvelope A).choose_spec.choose_spec.choose

/-- Definitional formula for `AddCommGroup.toEssentialDivisibleHull A`. -/
lemma toEssentialDivisibleHull_def (A : Type u) [AddCommGroup A] :
    toEssentialDivisibleHull A =
      (exists_intInjectiveEnvelope A).choose_spec.choose_spec.choose := rfl

/-- The `ℤ`-linear map `(toEssentialDivisibleHull A).toIntLinearMap` is an injective envelope of
`A`. -/
theorem isInjectiveEnvelope_toEssentialDivisibleHull (A : Type u) [AddCommGroup A] :
    TauCeti.IsInjectiveEnvelope (toEssentialDivisibleHull A).toIntLinearMap :=
  (exists_intInjectiveEnvelope A).choose_spec.choose_spec.choose_spec

/-- `AddCommGroup.EssentialDivisibleHull A` is injective as a `ℤ`-module. -/
instance instModuleInjectiveEssentialDivisibleHull (A : Type u) [AddCommGroup A] :
    Module.Injective ℤ (EssentialDivisibleHull A) :=
  (isInjectiveEnvelope_toEssentialDivisibleHull A).moduleInjective

/-- `AddCommGroup.EssentialDivisibleHull A` is divisible (`PaperLib.AddCommGroup.IsDivisible`). -/
instance instIsDivisibleEssentialDivisibleHull (A : Type u) [AddCommGroup A] :
    IsDivisible (EssentialDivisibleHull A) :=
  isDivisible_of_moduleInjective (EssentialDivisibleHull A)

/-- `AddCommGroup.toEssentialDivisibleHull A` is essential. -/
theorem isEssential_toEssentialDivisibleHull (A : Type u) [AddCommGroup A] :
    (toEssentialDivisibleHull A).IsEssential :=
  (isInjectiveEnvelope_toEssentialDivisibleHull A).isEssential_toAddMonoidHom

/-- `AddCommGroup.toEssentialDivisibleHull A` is injective. -/
theorem toEssentialDivisibleHull_injective (A : Type u) [AddCommGroup A] :
    Function.Injective (toEssentialDivisibleHull A) :=
  (isEssential_toEssentialDivisibleHull A).injective

/-- Injectivity rewrite for `AddCommGroup.toEssentialDivisibleHull A`. -/
@[simp]
lemma toEssentialDivisibleHull_inj {A : Type u} [AddCommGroup A] {a b : A} :
    toEssentialDivisibleHull A a = toEssentialDivisibleHull A b ↔ a = b :=
  (toEssentialDivisibleHull_injective A).eq_iff

/-- Kernel characterization for `AddCommGroup.toEssentialDivisibleHull A`. -/
@[simp]
lemma toEssentialDivisibleHull_eq_zero_iff {A : Type u} [AddCommGroup A] {a : A} :
    toEssentialDivisibleHull A a = 0 ↔ a = 0 :=
  map_eq_zero_iff (toEssentialDivisibleHull A) (toEssentialDivisibleHull_injective A)

/-- Universal comparison into any divisible extension: any injective `g : A →+ D` into a
divisible abelian group `D` extends to an injective homomorphism `EssentialDivisibleHull A →+ D`. -/
theorem exists_injective_comp_toEssentialDivisibleHull {A : Type u} [AddCommGroup A]
    {D : Type v} [AddCommGroup D] [IsDivisible D] {g : A →+ D} (hg : Function.Injective g) :
    ∃ h : EssentialDivisibleHull A →+ D,
      h.comp (toEssentialDivisibleHull A) = g ∧ Function.Injective h := by
  have _ : Module.Injective ℤ D := IsDivisible.moduleInjective D
  have hEnv := isInjectiveEnvelope_toEssentialDivisibleHull A
  obtain ⟨h, hcomp, hinj⟩ := TauCeti.IsEssential.exists_injective hEnv.isEssential_range
    hEnv.injective (g := g.toIntLinearMap) hg
  exact ⟨h.toAddMonoidHom, AddMonoidHom.ext fun a ↦ LinearMap.congr_fun hcomp a, hinj⟩

/-- **Uniqueness of the essential divisible hull**: if `i : A →+ D` is an essential embedding into
a divisible abelian group `D`, then there exists an additive isomorphism
`e : EssentialDivisibleHull A ≃+ D` commuting with `toEssentialDivisibleHull A` and `i`. -/
theorem exists_addEquiv_essentialDivisibleHull {A : Type u} [AddCommGroup A]
    {D : Type v} [AddCommGroup D] [IsDivisible D] {i : A →+ D} (hi : i.IsEssential) :
    ∃ e : EssentialDivisibleHull A ≃+ D,
      e.toAddMonoidHom.comp (toEssentialDivisibleHull A) = i := by
  have hEnvA := isInjectiveEnvelope_toEssentialDivisibleHull A
  have hEnvD : TauCeti.IsInjectiveEnvelope i.toIntLinearMap :=
    ⟨IsDivisible.moduleInjective D, hi.injective,
      ((AddMonoidHom.isEssential_iff_isEssential_range_toIntLinearMap i).mp hi).2⟩
  obtain ⟨e, he⟩ := TauCeti.IsInjectiveEnvelope.exists_linearEquiv hEnvA hEnvD
  exact ⟨e.toAddEquiv, AddMonoidHom.ext fun a ↦ LinearMap.congr_fun he a⟩

/-- `EssentialDivisibleHull A` is a subsingleton if and only if `A` is a subsingleton. -/
theorem subsingleton_essentialDivisibleHull_iff (A : Type u) [AddCommGroup A] :
    Subsingleton (EssentialDivisibleHull A) ↔ Subsingleton A := by
  refine ⟨fun _ ↦ (toEssentialDivisibleHull_injective A).subsingleton, fun _ ↦ ?_⟩
  have hr : LinearMap.range (toEssentialDivisibleHull A).toIntLinearMap = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a 0, map_zero]
  have hess := (isInjectiveEnvelope_toEssentialDivisibleHull A).isEssential_range
  rw [hr, TauCeti.isEssential_bot_iff] at hess
  exact ⟨fun x y ↦ by
    have hxy : Submodule.span ℤ ({x - y} : Set (EssentialDivisibleHull A)) = ⊥ :=
      Subsingleton.elim _ _
    exact sub_eq_zero.mp ((Submodule.mem_bot ℤ).mp (hxy ▸ Submodule.subset_span rfl))⟩

/-- `EssentialDivisibleHull A` is subsingleton whenever `A` is subsingleton. -/
instance instSubsingletonEssentialDivisibleHull (A : Type u) [AddCommGroup A] [Subsingleton A] :
    Subsingleton (EssentialDivisibleHull A) :=
  (subsingleton_essentialDivisibleHull_iff A).mpr ‹_›

/-- `EssentialDivisibleHull A` is nontrivial if and only if `A` is nontrivial. -/
theorem nontrivial_essentialDivisibleHull_iff (A : Type u) [AddCommGroup A] :
    Nontrivial (EssentialDivisibleHull A) ↔ Nontrivial A := by
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
    subsingleton_essentialDivisibleHull_iff]

/-- `EssentialDivisibleHull A` is nontrivial whenever `A` is nontrivial. -/
instance instNontrivialEssentialDivisibleHull (A : Type u) [AddCommGroup A] [Nontrivial A] :
    Nontrivial (EssentialDivisibleHull A) :=
  (nontrivial_essentialDivisibleHull_iff A).mpr ‹_›

/-- For prime `p`, `EssentialDivisibleHull A` has an element of additive order `p` if and only if
`A` does. -/
theorem exists_addOrderOf_essentialDivisibleHull_iff (A : Type u) [AddCommGroup A] {p : ℕ}
    (hp : p.Prime) :
    (∃ x : EssentialDivisibleHull A, addOrderOf x = p) ↔ ∃ a : A, addOrderOf a = p :=
  (isEssential_toEssentialDivisibleHull A).exists_addOrderOf_eq_prime_iff hp

/-- For prime `p`, `EssentialDivisibleHull A` is $p'$-torsion-free if and only if `A` is. -/
theorem isPrimeToPTorsionFree_essentialDivisibleHull_iff (A : Type u) [AddCommGroup A] {p : ℕ}
    (hp : p.Prime) :
    AddGroup.IsPrimeToPTorsionFree p (EssentialDivisibleHull A) ↔
      AddGroup.IsPrimeToPTorsionFree p A :=
  (isEssential_toEssentialDivisibleHull A).isPrimeToPTorsionFree_iff hp
end AddCommGroup

namespace AddGroup
/-- The essential divisible hull of a $p'$-torsion-free abelian group (`p.Prime`) is
$p'$-torsion-free. -/
theorem IsPrimeToPTorsionFree.essentialDivisibleHull {p : ℕ} (hp : p.Prime)
    {A : Type u} [AddCommGroup A] (hA : AddGroup.IsPrimeToPTorsionFree p A) :
    AddGroup.IsPrimeToPTorsionFree p (AddCommGroup.EssentialDivisibleHull A) :=
  (AddCommGroup.isPrimeToPTorsionFree_essentialDivisibleHull_iff A hp).mpr hA
end AddGroup

namespace AddCommGroup
/-- `EssentialDivisibleHull A` is torsion-free if and only if `A` is torsion-free. -/
theorem isAddTorsionFree_essentialDivisibleHull_iff (A : Type u) [AddCommGroup A] :
    IsAddTorsionFree (EssentialDivisibleHull A) ↔ IsAddTorsionFree A :=
  (isEssential_toEssentialDivisibleHull A).isAddTorsionFree_iff

/-- The essential divisible hull of a torsion-free abelian group is torsion-free. -/
instance instIsAddTorsionFreeEssentialDivisibleHull (A : Type u) [AddCommGroup A]
    [IsAddTorsionFree A] : IsAddTorsionFree (EssentialDivisibleHull A) :=
  (isAddTorsionFree_essentialDivisibleHull_iff A).mpr ‹_›
end AddCommGroup
end AdditiveEssentialDivisibleHull

/-! ### Multiplicative Divisibility and Essential Divisible Hulls -/
section MultiplicativeEssentialDivisibleHull
universe u v
namespace CommGroup
/-- Mixin class asserting that a multiplicative group `G` is divisible: for every `g : G` and
`n > 0`, there exists `h : G` with `h ^ n = g`. -/
class IsDivisible (G : Type*) [Group G] : Prop where
  /-- Existence of an $n$-th root `h ^ n = g` for every `g : G` and `n > 0`. -/
  exists_pow_eq : ∀ (g : G) (n : ℕ), 0 < n → ∃ h : G, h ^ n = g

/-- Characterization of `CommGroup.IsDivisible G`. -/
@[simp, grind =]
lemma isDivisible_iff (G : Type*) [Group G] :
    IsDivisible G ↔ ∀ (g : G) (n : ℕ), 0 < n → ∃ h : G, h ^ n = g :=
  ⟨fun h ↦ h.exists_pow_eq, fun h ↦ ⟨h⟩⟩

/-- A group satisfies `CommGroup.IsDivisible` if and only if it satisfies `IsRootableBy G ℕ`. -/
theorem isDivisible_iff_rootableByNat (G : Type*) [Group G] :
    IsDivisible G ↔ IsRootableBy G ℕ :=
  ⟨fun h ↦ (isRootableBy_iff_pow_surjective G ℕ).mpr fun hn g ↦
      h.exists_pow_eq g _ (Nat.pos_of_ne_zero hn),
    fun _ ↦ ⟨fun g _ hn ↦ IsRootableBy.surjective_pow G ℕ hn.ne' g⟩⟩

/-- Every `IsRootableBy G ℕ` group satisfies `CommGroup.IsDivisible`. -/
instance instIsDivisibleOfRootableByNat (G : Type*) [Group G] [IsRootableBy G ℕ] :
    IsDivisible G :=
  (isDivisible_iff_rootableByNat G).mpr inferInstance

/-- Divisibility of groups is invariant under multiplicative group isomorphisms. -/
theorem isDivisible_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsDivisible G ↔ IsDivisible H := by
  simp only [isDivisible_iff]
  refine ⟨fun hG y n hn ↦ ?_, fun hH x n hn ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hG (e.symm y) n hn
    exact ⟨e x, by rw [← map_pow, hx, e.apply_symm_apply]⟩
  · obtain ⟨y, hy⟩ := hH (e x) n hn
    exact ⟨e.symm y, by rw [← map_pow, hy, e.symm_apply_apply]⟩

/-- `Multiplicative A` is divisible if and only if `A` is additively divisible. -/
theorem isDivisible_multiplicative_iff (A : Type*) [AddCommGroup A] :
    IsDivisible (Multiplicative A) ↔ PaperLib.AddCommGroup.IsDivisible A := by
  simp only [isDivisible_iff, PaperLib.AddCommGroup.isDivisible_iff]
  exact ⟨fun h x n hn ↦ let ⟨y, hy⟩ := h (Multiplicative.ofAdd x) n hn; ⟨y.toAdd, hy⟩,
    fun h x n hn ↦ let ⟨y, hy⟩ := h x.toAdd n hn; ⟨Multiplicative.ofAdd y, hy⟩⟩

/-- `Multiplicative A` is divisible whenever `A` is additively divisible. -/
instance instIsDivisibleMultiplicative (A : Type*) [AddCommGroup A]
    [PaperLib.AddCommGroup.IsDivisible A] : IsDivisible (Multiplicative A) :=
  (isDivisible_multiplicative_iff A).mpr ‹_›

/-- `Additive G` is additively divisible if and only if `G` is divisible
(`CommGroup.IsDivisible`). -/
theorem isDivisible_additive_iff (G : Type*) [CommGroup G] :
    PaperLib.AddCommGroup.IsDivisible (Additive G) ↔ IsDivisible G := by
  simp only [PaperLib.AddCommGroup.isDivisible_iff, isDivisible_iff]
  exact ⟨fun h g n hn ↦ let ⟨y, hy⟩ := h (Additive.ofMul g) n hn; ⟨y.toMul, hy⟩,
    fun h x n hn ↦ let ⟨y, hy⟩ := h x.toMul n hn; ⟨Additive.ofMul y, hy⟩⟩

/-- `Additive G` is additively divisible whenever `G` is divisible (`CommGroup.IsDivisible`). -/
instance instIsDivisibleAdditive (G : Type*) [CommGroup G] [IsDivisible G] :
    PaperLib.AddCommGroup.IsDivisible (Additive G) :=
  (isDivisible_additive_iff G).mpr ‹_›

/-- Canonical essential divisible hull of a commutative group `G` in the same universe. -/
noncomputable def EssentialDivisibleHull (G : Type u) [CommGroup G] : Type u :=
  Multiplicative (AddCommGroup.EssentialDivisibleHull (Additive G))

/-- Commutative group structure on `CommGroup.EssentialDivisibleHull G`. -/
noncomputable instance instCommGroupEssentialDivisibleHull (G : Type u) [CommGroup G] :
    CommGroup (EssentialDivisibleHull G) :=
  inferInstanceAs (CommGroup (Multiplicative (AddCommGroup.EssentialDivisibleHull (Additive G))))

/-- `CommGroup.EssentialDivisibleHull G` is divisible (`CommGroup.IsDivisible`). -/
instance instIsDivisibleEssentialDivisibleHull (G : Type u) [CommGroup G] :
    IsDivisible (EssentialDivisibleHull G) :=
  instIsDivisibleMultiplicative (AddCommGroup.EssentialDivisibleHull (Additive G))

/-- Explicit theorem form of divisibility of `CommGroup.EssentialDivisibleHull G`. -/
theorem isDivisible_essentialDivisibleHull (G : Type u) [CommGroup G] :
    IsDivisible (EssentialDivisibleHull G) := inferInstance

/-- Canonical embedding of `G` into its essential divisible hull `EssentialDivisibleHull G`. -/
noncomputable def toEssentialDivisibleHull (G : Type u) [CommGroup G] :
    G →* EssentialDivisibleHull G :=
  (AddCommGroup.toEssentialDivisibleHull (Additive G)).toMultiplicativeRight

/-- Definitional formula for `CommGroup.toEssentialDivisibleHull G`. -/
lemma toEssentialDivisibleHull_def (G : Type u) [CommGroup G] :
    toEssentialDivisibleHull G =
      (AddCommGroup.toEssentialDivisibleHull (Additive G)).toMultiplicativeRight := rfl

/-- `CommGroup.toEssentialDivisibleHull G` is essential. -/
theorem isEssential_toEssentialDivisibleHull (G : Type u) [CommGroup G] :
    (toEssentialDivisibleHull G).IsEssential :=
  (MonoidHom.isEssential_toMultiplicativeRight_iff _).mpr
    (AddCommGroup.isEssential_toEssentialDivisibleHull (Additive G))

/-- `CommGroup.toEssentialDivisibleHull G` is injective. -/
theorem toEssentialDivisibleHull_injective (G : Type u) [CommGroup G] :
    Function.Injective (toEssentialDivisibleHull G) :=
  (isEssential_toEssentialDivisibleHull G).injective

/-- Injectivity rewrite for `CommGroup.toEssentialDivisibleHull G`. -/
@[simp] lemma toEssentialDivisibleHull_inj {G : Type u} [CommGroup G] {a b : G} :
    toEssentialDivisibleHull G a = toEssentialDivisibleHull G b ↔ a = b :=
  (toEssentialDivisibleHull_injective G).eq_iff

/-- Kernel characterization for `CommGroup.toEssentialDivisibleHull G`. -/
@[simp] lemma toEssentialDivisibleHull_eq_one_iff {G : Type u} [CommGroup G] {a : G} :
    toEssentialDivisibleHull G a = 1 ↔ a = 1 :=
  map_eq_one_iff (toEssentialDivisibleHull G) (toEssentialDivisibleHull_injective G)

/-- Universal comparison into any divisible commutative group extension `D`. -/
theorem exists_injective_comp_toEssentialDivisibleHull {G : Type u} [CommGroup G]
    {D : Type v} [CommGroup D] [IsDivisible D] {g : G →* D} (hg : Function.Injective g) :
    ∃ h : EssentialDivisibleHull G →* D,
      h.comp (toEssentialDivisibleHull G) = g ∧ Function.Injective h := by
  have hg_add : Function.Injective g.toAdditive := fun a b hab ↦
    Additive.toMul.injective (hg (by simpa using hab))
  obtain ⟨h, hcomp, hinj⟩ :=
    AddCommGroup.exists_injective_comp_toEssentialDivisibleHull (D := Additive D) hg_add
  exact ⟨AddMonoidHom.toMultiplicativeLeft h,
    MonoidHom.ext fun x ↦ Additive.ofMul.injective (DFunLike.congr_fun hcomp (Additive.ofMul x)),
    fun a b hab ↦ Multiplicative.toAdd.injective (hinj (Additive.toMul.injective hab))⟩

/-- **Uniqueness of the multiplicative essential divisible hull**: any essential embedding of `G`
into a divisible commutative group `D` extends via a multiplicative isomorphism from
`EssentialDivisibleHull G` to `D`. -/
theorem exists_mulEquiv_essentialDivisibleHull {G : Type u} [CommGroup G]
    {D : Type v} [CommGroup D] [IsDivisible D] {i : G →* D} (hi : i.IsEssential) :
    ∃ e : EssentialDivisibleHull G ≃* D, e.toMonoidHom.comp (toEssentialDivisibleHull G) = i := by
  obtain ⟨e, he⟩ := AddCommGroup.exists_addEquiv_essentialDivisibleHull
    (D := Additive D) ((MonoidHom.isEssential_toAdditive_iff i).mpr hi)
  exact ⟨AddEquiv.toMultiplicativeLeft e,
    MonoidHom.ext fun g ↦ Additive.ofMul.injective (DFunLike.congr_fun he (Additive.ofMul g))⟩

/-- `CommGroup.EssentialDivisibleHull G` is a subsingleton if and only if `G` is a
subsingleton. -/
theorem subsingleton_essentialDivisibleHull_iff (G : Type u) [CommGroup G] :
    Subsingleton (EssentialDivisibleHull G) ↔ Subsingleton G := by
  refine ⟨fun _ ↦ (toEssentialDivisibleHull_injective G).subsingleton, fun _ ↦ ?_⟩
  exact (AddCommGroup.subsingleton_essentialDivisibleHull_iff (Additive G)).mpr
    ⟨fun a b ↦ Additive.toMul.injective (Subsingleton.elim a.toMul b.toMul)⟩

/-- `CommGroup.EssentialDivisibleHull G` is subsingleton whenever `G` is subsingleton. -/
instance instSubsingletonEssentialDivisibleHull (G : Type u) [CommGroup G] [Subsingleton G] :
    Subsingleton (EssentialDivisibleHull G) :=
  (subsingleton_essentialDivisibleHull_iff G).mpr ‹_›

/-- `CommGroup.EssentialDivisibleHull G` is nontrivial if and only if `G` is nontrivial. -/
theorem nontrivial_essentialDivisibleHull_iff (G : Type u) [CommGroup G] :
    Nontrivial (EssentialDivisibleHull G) ↔ Nontrivial G := by
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
    subsingleton_essentialDivisibleHull_iff]

/-- `CommGroup.EssentialDivisibleHull G` is nontrivial whenever `G` is nontrivial. -/
instance instNontrivialEssentialDivisibleHull (G : Type u) [CommGroup G] [Nontrivial G] :
    Nontrivial (EssentialDivisibleHull G) :=
  (nontrivial_essentialDivisibleHull_iff G).mpr ‹_›

/-- For prime `p`, `CommGroup.EssentialDivisibleHull G` has an element of order `p` if and only if
`G` does. -/
theorem exists_orderOf_essentialDivisibleHull_iff (G : Type u) [CommGroup G] {p : ℕ}
    (hp : p.Prime) :
    (∃ x : EssentialDivisibleHull G, orderOf x = p) ↔ ∃ g : G, orderOf g = p :=
  (isEssential_toEssentialDivisibleHull G).exists_orderOf_eq_prime_iff hp

/-- For prime `p`, `CommGroup.EssentialDivisibleHull G` is $p'$-torsion-free if and only if `G`
is. -/
theorem isPrimeToPTorsionFree_essentialDivisibleHull_iff (G : Type u) [CommGroup G] {p : ℕ}
    (hp : p.Prime) :
    Group.IsPrimeToPTorsionFree p (EssentialDivisibleHull G) ↔
      Group.IsPrimeToPTorsionFree p G :=
  (isEssential_toEssentialDivisibleHull G).isPrimeToPTorsionFree_iff hp
end CommGroup

namespace Group
/-- The essential divisible hull of a $p'$-torsion-free commutative group (`p.Prime`) is
$p'$-torsion-free. -/
theorem IsPrimeToPTorsionFree.essentialDivisibleHull {p : ℕ} (hp : p.Prime)
    {G : Type u} [CommGroup G] (hG : Group.IsPrimeToPTorsionFree p G) :
    Group.IsPrimeToPTorsionFree p (CommGroup.EssentialDivisibleHull G) :=
  (CommGroup.isPrimeToPTorsionFree_essentialDivisibleHull_iff G hp).mpr hG
end Group

namespace CommGroup
/-- `CommGroup.EssentialDivisibleHull G` is torsion-free if and only if `G` is torsion-free. -/
theorem isMulTorsionFree_essentialDivisibleHull_iff (G : Type u) [CommGroup G] :
    IsMulTorsionFree (EssentialDivisibleHull G) ↔ IsMulTorsionFree G :=
  (isEssential_toEssentialDivisibleHull G).isMulTorsionFree_iff

/-- The essential divisible hull of a torsion-free commutative group is torsion-free. -/
instance instIsMulTorsionFreeEssentialDivisibleHull (G : Type u) [CommGroup G]
    [IsMulTorsionFree G] : IsMulTorsionFree (EssentialDivisibleHull G) :=
  (isMulTorsionFree_essentialDivisibleHull_iff G).mpr ‹_›
end CommGroup
end MultiplicativeEssentialDivisibleHull

/-! ### Cartesian Powers and Concrete Separation Witnesses -/
section CartesianPowersAndWitnesses
universe u
/-- A dependent product `∀ i, G i` has an element of prime order `q` if and only if some factor
`G i` does. -/
@[to_additive
  /-- A dependent product `∀ i, G i` has an element of prime additive order `q` if and only if
  some factor `G i` does. -/]
theorem Group.exists_orderOf_pi_iff {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {q : ℕ} (hq : q.Prime) :
    (∃ f : ∀ i, G i, orderOf f = q) ↔ ∃ (i : ι) (g : G i), orderOf g = q := by
  classical
  let _ : Fact q.Prime := ⟨hq⟩
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨i, g, hg⟩ ↦ ⟨Pi.mulSingle i g, ?_⟩⟩
  · rw [orderOf_eq_prime_iff] at hf
    obtain ⟨i, hi⟩ : ∃ i : ι, f i ≠ 1 := by by_contra! h; exact hf.2 (funext h)
    exact ⟨i, f i, orderOf_eq_prime (congrFun hf.1 i) hi⟩
  · change orderOf (MonoidHom.mulSingle G i g) = q
    rw [orderOf_injective (MonoidHom.mulSingle G i) (Pi.mulSingle_injective i) g, hg]

/-- For `[Nonempty ι]` and prime `q`, the Cartesian power `ι → G` has an element of order `q` if
and only if `G` does. -/
@[to_additive
  /-- For `[Nonempty ι]` and prime `q`, the Cartesian power `ι → G` has an element of additive
  order `q` if and only if `G` does. -/]
theorem Group.exists_orderOf_fun_iff {ι : Type*} [Nonempty ι] {G : Type*} [Group G]
    {q : ℕ} (hq : q.Prime) :
    (∃ f : ι → G, orderOf f = q) ↔ ∃ g : G, orderOf g = q := by
  rw [Group.exists_orderOf_pi_iff hq]
  exact ⟨fun ⟨_, g, hg⟩ ↦ ⟨g, hg⟩, fun ⟨g, hg⟩ ↦ ⟨Classical.arbitrary ι, g, hg⟩⟩

/-- For `[Nonempty ι]`, the Cartesian power `ι → G` is torsion-free if and only if `G` is
torsion-free. -/
@[to_additive
  /-- For `[Nonempty ι]`, the Cartesian power `ι → G` is additively torsion-free if and only if
  `G` is additively torsion-free. -/]
theorem Group.isMulTorsionFree_fun_iff {ι : Type*} [Nonempty ι] {G : Type*} [Group G] :
    IsMulTorsionFree (ι → G) ↔ IsMulTorsionFree G := by
  refine ⟨fun hpi ↦ ?_, fun _ ↦ Pi.instIsMulTorsionFree⟩
  let diag : G →* (ι → G) := { toFun := fun g _ ↦ g, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  exact Function.Injective.isMulTorsionFree diag fun _ _ hab ↦
    congrArg (fun f : ι → G ↦ f (Classical.arbitrary ι)) hab

/-- For `[Nonempty ι]` and prime `q`, `ι → AddCommGroup.EssentialDivisibleHull A` has an element
of additive order `q` if and only if `A` does. -/
theorem AddCommGroup.exists_addOrderOf_fun_essentialDivisibleHull_iff {ι : Type*} [Nonempty ι]
    (A : Type u) [AddCommGroup A] {q : ℕ} (hq : q.Prime) :
    (∃ f : ι → EssentialDivisibleHull A, addOrderOf f = q) ↔ ∃ a : A, addOrderOf a = q :=
  (AddGroup.exists_addOrderOf_fun_iff hq).trans (exists_addOrderOf_essentialDivisibleHull_iff A hq)

/-- For `[Nonempty ι]` and prime `q`, `ι → CommGroup.EssentialDivisibleHull G` has an element of
order `q` if and only if `G` does. -/
theorem CommGroup.exists_orderOf_fun_essentialDivisibleHull_iff {ι : Type*} [Nonempty ι]
    (G : Type u) [CommGroup G] {q : ℕ} (hq : q.Prime) :
    (∃ f : ι → EssentialDivisibleHull G, orderOf f = q) ↔ ∃ g : G, orderOf g = q :=
  (Group.exists_orderOf_fun_iff hq).trans (exists_orderOf_essentialDivisibleHull_iff G hq)

/-- For `[Nonempty ι]` and prime `p`, `ι → AddCommGroup.EssentialDivisibleHull A` is
$p'$-torsion-free if and only if `A` is. -/
theorem AddCommGroup.isPrimeToPTorsionFree_fun_essentialDivisibleHull_iff {ι : Type*} [Nonempty ι]
    (A : Type u) [AddCommGroup A] {p : ℕ} (hp : p.Prime) :
    AddGroup.IsPrimeToPTorsionFree p (ι → EssentialDivisibleHull A) ↔
      AddGroup.IsPrimeToPTorsionFree p A :=
  (AddGroup.isPrimeToPTorsionFree_fun_iff hp).trans
    (isPrimeToPTorsionFree_essentialDivisibleHull_iff A hp)

/-- For `[Nonempty ι]` and prime `p`, `ι → CommGroup.EssentialDivisibleHull G` is
$p'$-torsion-free if and only if `G` is. -/
theorem CommGroup.isPrimeToPTorsionFree_fun_essentialDivisibleHull_iff {ι : Type*} [Nonempty ι]
    (G : Type u) [CommGroup G] {p : ℕ} (hp : p.Prime) :
    Group.IsPrimeToPTorsionFree p (ι → EssentialDivisibleHull G) ↔
      Group.IsPrimeToPTorsionFree p G :=
  (Group.isPrimeToPTorsionFree_fun_iff hp).trans
    (isPrimeToPTorsionFree_essentialDivisibleHull_iff G hp)

/-- For `[Nonempty ι]`, `ι → AddCommGroup.EssentialDivisibleHull A` is torsion-free if and only
if `A` is. -/
theorem AddCommGroup.isAddTorsionFree_fun_essentialDivisibleHull_iff {ι : Type*} [Nonempty ι]
    (A : Type u) [AddCommGroup A] :
    IsAddTorsionFree (ι → EssentialDivisibleHull A) ↔ IsAddTorsionFree A :=
  (AddGroup.isAddTorsionFree_fun_iff).trans (isAddTorsionFree_essentialDivisibleHull_iff A)

/-- For `[Nonempty ι]`, `ι → CommGroup.EssentialDivisibleHull G` is torsion-free if and only if
`G` is. -/
theorem CommGroup.isMulTorsionFree_fun_essentialDivisibleHull_iff {ι : Type*} [Nonempty ι]
    (G : Type u) [CommGroup G] :
    IsMulTorsionFree (ι → EssentialDivisibleHull G) ↔ IsMulTorsionFree G :=
  (Group.isMulTorsionFree_fun_iff).trans (isMulTorsionFree_essentialDivisibleHull_iff G)

private lemma exists_addOrderOf_zmod_of_dvd {n q : ℕ} [NeZero n] (hq : q.Prime) (hdvd : q ∣ n) :
    ∃ x : ZMod n, addOrderOf x = q := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hnq_lt : n / q < n := Nat.div_lt_self (NeZero.pos n) hq.one_lt
  refine ⟨((n / q : ℕ) : ZMod n), addOrderOf_eq_prime ?_ ?_⟩
  · rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_self]
  · intro h0
    have hd : n ∣ n / q := (ZMod.natCast_eq_zero_iff (n / q) n).mp h0
    have hpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hdvd) hq.pos
    exact (Nat.le_of_dvd hpos hd).not_gt hnq_lt

private lemma not_exists_addOrderOf_zmod_of_not_dvd {n q : ℕ}
    (hnd : ¬ q ∣ n) : ¬ ∃ x : ZMod n, addOrderOf x = q := by
  rintro ⟨x, hx⟩
  have hd : addOrderOf x ∣ Nat.card (ZMod n) := addOrderOf_dvd_natCard x
  rw [hx, Nat.card_zmod] at hd
  exact hnd hd

private lemma exists_addOrderOf_fun_hull_zmod {ι : Type*} [Nonempty ι] {n q : ℕ} [NeZero n]
    (hq : q.Prime) (hdvd : q ∣ n) :
    ∃ f : ι → AddCommGroup.EssentialDivisibleHull (ZMod n), addOrderOf f = q :=
  (AddCommGroup.exists_addOrderOf_fun_essentialDivisibleHull_iff (ZMod n) hq).mpr
    (exists_addOrderOf_zmod_of_dvd hq hdvd)

private lemma not_exists_addOrderOf_fun_hull_zmod {ι : Type*} [Nonempty ι] {n q : ℕ}
    (hq : q.Prime) (hnd : ¬ q ∣ n) :
    ¬ ∃ f : ι → AddCommGroup.EssentialDivisibleHull (ZMod n), addOrderOf f = q := by
  rw [AddCommGroup.exists_addOrderOf_fun_essentialDivisibleHull_iff (ZMod n) hq]
  exact not_exists_addOrderOf_zmod_of_not_dvd hnd

/-- Concrete witness: `AddCommGroup.EssentialDivisibleHull (ZMod 30)` (and every nonempty
Cartesian power of it) is nontrivial, divisible, contains elements of prime orders `2`, `3`, and
`5`, and contains no elements of prime orders `7`, `13`, or `19`. -/
theorem AddCommGroup.exists_addOrderOf_essentialDivisibleHull_zmod_thirty {ι : Type*}
    [Nonempty ι] :
    Nontrivial (EssentialDivisibleHull (ZMod 30)) ∧
      IsDivisible (EssentialDivisibleHull (ZMod 30)) ∧
      (∃ f : ι → EssentialDivisibleHull (ZMod 30), addOrderOf f = 2) ∧
      (∃ f : ι → EssentialDivisibleHull (ZMod 30), addOrderOf f = 3) ∧
      (∃ f : ι → EssentialDivisibleHull (ZMod 30), addOrderOf f = 5) ∧
      (¬ ∃ f : ι → EssentialDivisibleHull (ZMod 30), addOrderOf f = 7) ∧
      (¬ ∃ f : ι → EssentialDivisibleHull (ZMod 30), addOrderOf f = 13) ∧
      (¬ ∃ f : ι → EssentialDivisibleHull (ZMod 30), addOrderOf f = 19) := by
  have _ : Fact (1 < 30) := ⟨by decide⟩
  exact ⟨inferInstance, inferInstance,
    exists_addOrderOf_fun_hull_zmod Nat.prime_two (by decide),
    exists_addOrderOf_fun_hull_zmod Nat.prime_three (by decide),
    exists_addOrderOf_fun_hull_zmod Nat.prime_five (by decide),
    not_exists_addOrderOf_fun_hull_zmod (by decide) (by decide),
    not_exists_addOrderOf_fun_hull_zmod (by decide) (by decide),
    not_exists_addOrderOf_fun_hull_zmod (by decide) (by decide)⟩

/-- Negative $2'$-torsion-freeness witness: `AddCommGroup.EssentialDivisibleHull (ZMod 30)` fails
to be $2'$-torsion-free because it contains an element of prime order `3`. -/
theorem AddCommGroup.not_isPrimeToPTorsionFree_two_essentialDivisibleHull_zmod_thirty :
    ¬ AddGroup.IsPrimeToPTorsionFree 2 (EssentialDivisibleHull (ZMod 30)) := by
  intro h
  obtain ⟨x, hx⟩ := (exists_addOrderOf_essentialDivisibleHull_iff (ZMod 30) Nat.prime_three).mpr
    (exists_addOrderOf_zmod_of_dvd Nat.prime_three (by decide))
  exact (AddGroup.isPrimeToPTorsionFree_iff_forall_addOrderOf_ne_prime Nat.prime_two _).mp h
    3 Nat.prime_three (by decide) x hx

/-- Concrete witness separating `AddCommGroup.EssentialDivisibleHull` from
`Mathlib.GroupTheory.DivisibleHull`: `AddCommGroup.EssentialDivisibleHull (ZMod 2)` is
nontrivial, divisible, and $2'$-torsion-free (though not torsion-free), whereas
`DivisibleHull (ZMod 2)` collapses to a subsingleton. -/
theorem AddCommGroup.nontrivial_essentialDivisibleHull_zmod_two_and_isPrimeToPTorsionFree :
    Nontrivial (EssentialDivisibleHull (ZMod 2)) ∧
      IsDivisible (EssentialDivisibleHull (ZMod 2)) ∧
      AddGroup.IsPrimeToPTorsionFree 2 (EssentialDivisibleHull (ZMod 2)) ∧
      ¬ IsAddTorsionFree (EssentialDivisibleHull (ZMod 2)) ∧
      Subsingleton (DivisibleHull (ZMod 2)) := by
  have _ : Fact (1 < 2) := ⟨by decide⟩
  have hz2_p : IsAddPGroup 2 (ZMod 2) := fun x ↦ ⟨1, by
    rw [pow_one, nsmul_eq_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]⟩
  have h2tf := (hz2_p.isPrimeToPTorsionFree Nat.prime_two).essentialDivisibleHull Nat.prime_two
  have hntf : ¬ IsAddTorsionFree (EssentialDivisibleHull (ZMod 2)) := fun htf ↦ by
    obtain ⟨x, hx⟩ := (exists_addOrderOf_essentialDivisibleHull_iff (ZMod 2) Nat.prime_two).mpr
      (exists_addOrderOf_zmod_of_dvd Nat.prime_two dvd_rfl)
    have hx0 : x = 0 := not_not.mp fun hne ↦
      not_isOfFinAddOrder_of_isAddTorsionFree hne (addOrderOf_pos_iff.mp (hx.symm ▸ Nat.two_pos))
    exact absurd (by rwa [hx0, addOrderOf_zero] at hx) (by decide)
  have hsub : Subsingleton (DivisibleHull (ZMod 2)) := subsingleton_iff.mpr fun x y ↦ by
    induction x using DivisibleHull.ind with | mk m s =>
    induction y using DivisibleHull.ind with | mk n t =>
    rw [DivisibleHull.mk_eq_mk]; refine ⟨⟨2, Nat.two_pos⟩, ?_⟩
    simp only [PNat.mk_coe, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_mul]
  exact ⟨inferInstance, inferInstance, h2tf, hntf, hsub⟩

/-- Multiplicative witness: `CommGroup.EssentialDivisibleHull (Multiplicative (ZMod 2))` is
nontrivial, divisible, and $2'$-torsion-free. -/
theorem CommGroup.nontrivial_essentialDivisibleHull_multiplicative_zmod_two :
    Nontrivial (EssentialDivisibleHull (Multiplicative (ZMod 2))) ∧
      IsDivisible (EssentialDivisibleHull (Multiplicative (ZMod 2))) ∧
      Group.IsPrimeToPTorsionFree 2 (EssentialDivisibleHull (Multiplicative (ZMod 2))) := by
  have _ : Fact (1 < 2) := ⟨by decide⟩
  have hz2 : IsPGroup 2 (Multiplicative (ZMod 2)) := fun g ↦ ⟨1, Multiplicative.toAdd.injective
    (by rw [pow_one, toAdd_pow, toAdd_one, nsmul_eq_mul,
      show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul])⟩
  exact ⟨inferInstance, inferInstance,
    (hz2.isPrimeToPTorsionFree Nat.prime_two).essentialDivisibleHull Nat.prime_two⟩

/-- Torsion-free witness: `AddCommGroup.EssentialDivisibleHull ℤ` is nontrivial, divisible, and
torsion-free (hence $p'$-torsion-free for every `p`). -/
theorem AddCommGroup.nontrivial_isAddTorsionFree_essentialDivisibleHull_int (p : ℕ) :
    Nontrivial (EssentialDivisibleHull ℤ) ∧ IsDivisible (EssentialDivisibleHull ℤ) ∧
      IsAddTorsionFree (EssentialDivisibleHull ℤ) ∧
      AddGroup.IsPrimeToPTorsionFree p (EssentialDivisibleHull ℤ) :=
  ⟨inferInstance, inferInstance, inferInstance,
    IsAddTorsionFree.isPrimeToPTorsionFree p (EssentialDivisibleHull ℤ)⟩
end CartesianPowersAndWitnesses
