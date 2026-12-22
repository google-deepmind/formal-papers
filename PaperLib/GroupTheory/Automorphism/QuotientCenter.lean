module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.GroupTheory.QuotientGroup.MulAut

import Mathlib.GroupTheory.PGroup

/-!
# Central Quotient Automorphisms and Short's Irreducibility Criterion

This module develops the induced action of group automorphisms on the central quotient
`G ⧸ Subgroup.center G` (specializing `TauCeti`'s `MulAut.mapQuotient` to `Subgroup.center G`),
characterizes irreducible automorphism actions on `G ⧸ Subgroup.center G`, proves the sharp minimal
positive exponent bound `2 * a` for `p ^ a + 1 ∣ p ^ k - 1`, extends `TauCeti`'s prime-order
automorphism theory (`TauCeti.GroupTheory.Automorphism.PrimeOrder`) to general automorphisms acting
transitively on non-identity elements and Short's irreducibility criterion via commuting
endomorphism evaluation subgroups and cyclic stabilizers, and constructs concrete positive and
negative `[Nontrivial]` witnesses on the quaternion group `QuaternionGroup 2` ($Q_8$).

## Main declarations

- `MulAut.quotientCenter`, `MulAut.ActsIrreduciblyOnQuotientCenter`,
  `MulAut.actsIrreduciblyOnQuotientCenter_iff_quotientCenter`,
  `MulEquiv.actsIrreduciblyOnQuotientCenter_iff`: central quotient automorphism homomorphism and
  irreducibility on `G ⧸ Subgroup.center G`.
- `Int.pow_add_one_dvd_pow_two_mul_sub_one`, `Nat.pow_add_one_dvd_pow_two_mul_sub_one`,
  `Nat.two_mul_le_of_pow_add_one_dvd_pow_sub_one`,
  `Nat.isLeast_pos_dvd_pow_sub_one_of_pow_add_one`: minimal positive exponent `2 * a` with
  `p ^ a + 1 ∣ p ^ k - 1`.
- `MulAut.orderOf_eq_of_transitive`, `MulAut.orderOf_eq_card_sub_one_of_transitive`,
  `MulAut.zpowersStabilizer`, `MulAut.evalCommEndSubgroup`, `MulAut.zpowersStabilizerEquiv`,
  `MulAut.mul_comm_of_transitive`, `MulAut.eq_top_of_pow_sub_one_invariant_of_transitive`,
  `MulAut.actsIrreduciblyOnQuotientCenter_pow_sub_one_of_transitive`: transitive automorphisms and
  Short's irreducibility criterion.
- `QuaternionGroup.quotientCenterTwoMulEquiv`, `QuaternionGroup.threeCycleAut`,
  `QuaternionGroup.actsIrreduciblyOnQuotientCenter_threeCycleAut`, `QuaternionGroup.cyclicSubgroup`,
  `QuaternionGroup.not_actsIrreduciblyOnQuotientCenter_conj_a_one`,
  `MulAut.exists_nontrivial_actsIrreduciblyOnQuotientCenter`,
  `MulAut.exists_nontrivial_center_ne_top_not_actsIrreduciblyOnQuotientCenter`: positive and
  negative irreducibility witnesses on $Q_8$.
-/

public section

/-! ### Central quotient automorphisms and irreducible central-quotient actions -/

namespace MulAut

variable {G : Type*} [Group G]

/-- The canonical group homomorphism $\mathrm{Aut}(G) \to \mathrm{Aut}(G / Z(G))$ induced by the
characteristic subgroup $Z(G)$ via `MulAut.mapQuotient`. -/
def quotientCenter : MulAut G →* MulAut (G ⧸ Subgroup.center G) :=
  mapQuotient (Subgroup.center G)

/-- `MulAut.quotientCenter` is `MulAut.mapQuotient` specialized to `Subgroup.center G`. -/
theorem quotientCenter_def : quotientCenter (G := G) = mapQuotient (Subgroup.center G) := by rfl

/-- Evaluating `MulAut.quotientCenter` on the central coset of `g` yields that of `α g`. -/
@[simp, grind =]
theorem quotientCenter_apply_mk (α : MulAut G) (g : G) :
    quotientCenter α (g : G ⧸ Subgroup.center G) = (α g : G ⧸ Subgroup.center G) := by
  rw [quotientCenter_def, mapQuotient_mk]

/-- Evaluating `MulAut.quotientCenter` on `QuotientGroup.mk' (Subgroup.center G) g` yields
`QuotientGroup.mk' (Subgroup.center G) (α g)`. -/
theorem quotientCenter_apply_mk' (α : MulAut G) (g : G) :
    quotientCenter α (QuotientGroup.mk' (Subgroup.center G) g) =
      QuotientGroup.mk' (Subgroup.center G) (α g) := by simp

/-- The inverse equivalence `(MulAut.quotientCenter α).symm` equals `MulAut.quotientCenter α⁻¹`. -/
@[simp, grind =]
theorem quotientCenter_symm (α : MulAut G) :
    (quotientCenter α).symm = quotientCenter α⁻¹ := by
  rw [← MulAut.inv_def, map_inv]

/-- Evaluating `MulAut.quotientCenter α ^ n` (`n : ℕ`) on the coset of `g` gives `(α ^ n) g`. -/
theorem quotientCenter_pow_apply_mk (α : MulAut G) (n : ℕ) (g : G) :
    (quotientCenter α ^ n) (g : G ⧸ Subgroup.center G) = ((α ^ n) g : G ⧸ Subgroup.center G) := by
  rw [← map_pow, quotientCenter_apply_mk]

/-- Evaluating `MulAut.quotientCenter α ^ n` (`n : ℤ`) on the coset of `g` gives `(α ^ n) g`. -/
theorem quotientCenter_zpow_apply_mk (α : MulAut G) (n : ℤ) (g : G) :
    (quotientCenter α ^ n) (g : G ⧸ Subgroup.center G) = ((α ^ n) g : G ⧸ Subgroup.center G) := by
  rw [← map_zpow, quotientCenter_apply_mk]

/-- Inner conjugation by `g : G` descends under `MulAut.quotientCenter` to inner conjugation by the
central coset `(g : G ⧸ Subgroup.center G)`. -/
@[simp, grind =]
theorem quotientCenter_conj (g : G) :
    quotientCenter (conj g) = conj (g : G ⧸ Subgroup.center G) := by
  ext x
  rcases QuotientGroup.mk_surjective x with ⟨y, rfl⟩
  simp [conj_apply]

/-- An automorphism `α : MulAut G` lies in the kernel of `MulAut.quotientCenter` if and only if
`g⁻¹ * α g ∈ Subgroup.center G` for every `g : G`. -/
@[grind =]
theorem mem_ker_quotientCenter_iff (α : MulAut G) :
    α ∈ (quotientCenter (G := G)).ker ↔ ∀ g : G, g⁻¹ * α g ∈ Subgroup.center G := by
  rw [quotientCenter_def, mem_ker_mapQuotient_iff]
  refine forall_congr' fun g ↦ ?_
  rw [eq_comm, QuotientGroup.eq]

/-- An automorphism `α : MulAut G` acts irreducibly on the central quotient `G ⧸ Subgroup.center G`
if `Subgroup.center G ≠ ⊤` and every `α`-invariant subgroup strictly containing `Subgroup.center G`
equals `⊤`. -/
def ActsIrreduciblyOnQuotientCenter (α : MulAut G) : Prop :=
  Subgroup.center G ≠ ⊤ ∧
    ∀ H : Subgroup G, Subgroup.center G < H → H.map α.toMonoidHom ≤ H → H = ⊤

/-- Unfolding characterization of `MulAut.ActsIrreduciblyOnQuotientCenter`. -/
@[simp, grind =]
theorem actsIrreduciblyOnQuotientCenter_iff (α : MulAut G) :
    α.ActsIrreduciblyOnQuotientCenter ↔
      Subgroup.center G ≠ ⊤ ∧
        ∀ H : Subgroup G, Subgroup.center G < H → H.map α.toMonoidHom ≤ H → H = ⊤ := by rfl

/-- If `α : MulAut G` acts irreducibly on `G ⧸ Subgroup.center G`, then `Subgroup.center G ≠ ⊤`. -/
theorem ActsIrreduciblyOnQuotientCenter.center_ne_top {α : MulAut G}
    (h : α.ActsIrreduciblyOnQuotientCenter) : Subgroup.center G ≠ ⊤ := h.1

/-- If `α : MulAut G` acts irreducibly on `G ⧸ Subgroup.center G`, then `G ⧸ Subgroup.center G` is
nontrivial. -/
theorem ActsIrreduciblyOnQuotientCenter.nontrivial_quotientCenter {α : MulAut G}
    (h : α.ActsIrreduciblyOnQuotientCenter) : Nontrivial (G ⧸ Subgroup.center G) :=
  QuotientGroup.nontrivial_iff.mpr h.1

/-- If `α : MulAut G` acts irreducibly on `G ⧸ Subgroup.center G`, then any `α`-invariant subgroup
strictly containing `Subgroup.center G` equals `⊤`. -/
theorem ActsIrreduciblyOnQuotientCenter.eq_top_of_center_lt {α : MulAut G}
    (h : α.ActsIrreduciblyOnQuotientCenter) {H : Subgroup G}
    (hH : Subgroup.center G < H) (hinv : H.map α.toMonoidHom ≤ H) : H = ⊤ :=
  h.2 H hH hinv

/-- No automorphism of a commutative group acts irreducibly on its central quotient. -/
theorem not_actsIrreduciblyOnQuotientCenter_of_commGroup {A : Type*} [CommGroup A]
    (α : MulAut A) : ¬ α.ActsIrreduciblyOnQuotientCenter :=
  fun h ↦ h.center_ne_top Subgroup.center_eq_top

/-- An automorphism `α : MulAut G` acts irreducibly on `G ⧸ Subgroup.center G` if and only if
`G ⧸ Subgroup.center G` is nontrivial and admits no proper nontrivial subgroup invariant under
`MulAut.quotientCenter α`. -/
theorem actsIrreduciblyOnQuotientCenter_iff_quotientCenter (α : MulAut G) :
    α.ActsIrreduciblyOnQuotientCenter ↔
      Nontrivial (G ⧸ Subgroup.center G) ∧
        ∀ K : Subgroup (G ⧸ Subgroup.center G),
          K ≠ ⊥ → K.map (quotientCenter α).toMonoidHom ≤ K → K = ⊤ := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective (Subgroup.center G)
  have hker : q.ker = Subgroup.center G := QuotientGroup.ker_mk' (Subgroup.center G)
  rw [actsIrreduciblyOnQuotientCenter_iff, QuotientGroup.nontrivial_iff]
  refine and_congr_right fun _ ↦ ⟨fun h K hKbot hKinv ↦ ?_, fun h H hHlt hHinv ↦ ?_⟩
  · let H := K.comap q
    have hZH : Subgroup.center G < H := by
      refine lt_of_le_of_ne (fun x hx ↦ ?_) fun heq ↦ hKbot (eq_bot_iff.mpr fun y hy ↦ ?_)
      · rw [← hker, MonoidHom.mem_ker] at hx
        rw [Subgroup.mem_comap, hx]
        exact K.one_mem
      · obtain ⟨x, rfl⟩ := hsurj y
        have hx : x ∈ q.ker := hker.symm ▸ (heq ▸ hy)
        exact Subgroup.mem_bot.mpr hx
    have hHinv : H.map α.toMonoidHom ≤ H := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Subgroup.mem_comap]
      have hqx : quotientCenter α (q x) ∈ K := hKinv ⟨q x, hx, rfl⟩
      rwa [quotientCenter_apply_mk'] at hqx
    have hHtop : H = ⊤ := h H hZH hHinv
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    exact (hHtop ▸ Subgroup.mem_top x : x ∈ H)
  · let K := H.map q
    have hKbot : K ≠ ⊥ := fun hbot ↦ ne_of_lt hHlt (le_antisymm hHlt.le fun x hx ↦ by
      have hqx : q x = 1 := Subgroup.mem_bot.mp (hbot ▸ ⟨x, hx, rfl⟩)
      rwa [← MonoidHom.mem_ker, hker] at hqx)
    have hKinv : K.map (quotientCenter α).toMonoidHom ≤ K := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨α x, hHinv ⟨x, hx, rfl⟩, by simp [q]⟩
    have hKtop : K = ⊤ := h K hKbot hKinv
    rw [eq_top_iff]
    intro x _
    rcases (hKtop ▸ Subgroup.mem_top (q x) : q x ∈ K) with ⟨y, hy, hyx⟩
    have hxy : y⁻¹ * x ∈ Subgroup.center G := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hyx, inv_mul_cancel]
    simpa using H.mul_mem hy (hHlt.le hxy)

end MulAut

namespace MulEquiv

variable {G H : Type*} [Group G] [Group H]

private theorem actsIrreduciblyOnQuotientCenter_of (e : G ≃* H) {α : MulAut G}
    (h : α.ActsIrreduciblyOnQuotientCenter) :
    MulAut.ActsIrreduciblyOnQuotientCenter (e.symm.trans (α.trans e)) := by
  have hcenter : (Subgroup.center H).comap e.toMonoidHom = Subgroup.center G :=
    (Subgroup.comap_equiv_eq_map_symm e (Subgroup.center H)).trans (Subgroup.map_center_eq e.symm)
  refine ⟨fun htop ↦ h.1 (by rw [← hcenter, htop]; rfl), fun K hKlt hKinv ↦ ?_⟩
  let K' := K.comap e.toMonoidHom
  have hK'lt : Subgroup.center G < K' := by
    rw [← hcenter]
    refine lt_of_le_of_ne (Subgroup.comap_mono hKlt.le) fun heq ↦ ne_of_lt hKlt ?_
    rw [← Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective
        (Subgroup.center H),
      ← Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective K, heq]
  have hK'inv : K'.map α.toMonoidHom ≤ K' := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [K'] using hKinv ⟨e x, hx, rfl⟩
  have hK'top : K' = ⊤ := h.2 K' hK'lt hK'inv
  rw [eq_top_iff]
  intro y _
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (hK'top ▸ Subgroup.mem_top x : x ∈ K')

/-- If `e : G ≃* H` is a group isomorphism, then the conjugated automorphism
`e.symm.trans (α.trans e) : MulAut H` acts irreducibly on `H ⧸ Subgroup.center H` if and only if
`α` acts irreducibly on `G ⧸ Subgroup.center G`. -/
theorem actsIrreduciblyOnQuotientCenter_iff (e : G ≃* H) (α : MulAut G) :
    MulAut.ActsIrreduciblyOnQuotientCenter (e.symm.trans (α.trans e)) ↔
      α.ActsIrreduciblyOnQuotientCenter := by
  refine ⟨fun h ↦ ?_, e.actsIrreduciblyOnQuotientCenter_of⟩
  have h' := e.symm.actsIrreduciblyOnQuotientCenter_of h
  have heq : e.symm.symm.trans ((e.symm.trans (α.trans e)).trans e.symm) = α := by ext x; simp
  rwa [heq] at h'

end MulEquiv

/-! ### Minimal positive exponent for divisibility by $p^a + 1$ -/

namespace Int

/-- For any integer `p : ℤ` and natural number `a : ℕ`, `p ^ a + 1` divides `p ^ (2 * a) - 1`. -/
theorem pow_add_one_dvd_pow_two_mul_sub_one (p : ℤ) (a : ℕ) :
    p ^ a + 1 ∣ p ^ (2 * a) - 1 := by
  refine ⟨p ^ a - 1, ?_⟩
  have hsq : p ^ (2 * a) - 1 = (p ^ a) ^ 2 - 1 ^ 2 := by rw [two_mul, pow_add, sq, sq, mul_one]
  rw [hsq, sq_sub_sq]

end Int

namespace Nat

/-- For any natural numbers `p ≥ 1` and `a`, `p ^ a + 1` divides `p ^ (2 * a) - 1`. -/
theorem pow_add_one_dvd_pow_two_mul_sub_one {p : ℕ} (hp : 1 ≤ p) (a : ℕ) :
    p ^ a + 1 ∣ p ^ (2 * a) - 1 := by
  rw [← Int.ofNat_dvd, Nat.cast_sub (Nat.one_le_pow (2 * a) p hp), Nat.cast_pow, Nat.cast_one]
  simpa using Int.pow_add_one_dvd_pow_two_mul_sub_one (p : ℤ) a

/-- For natural numbers `p ≥ 2`, `a`, and `k > 0`, if `p ^ a + 1 ∣ p ^ k - 1`, then `2 * a ≤ k`. -/
theorem two_mul_le_of_pow_add_one_dvd_pow_sub_one {p a k : ℕ}
    (hp : 2 ≤ p) (hk : 0 < k) (hdvd : p ^ a + 1 ∣ p ^ k - 1) :
    2 * a ≤ k := by
  by_contra hlt
  push Not at hlt
  by_cases hka : k ≤ a
  · have hlt_pow : p ^ k ≤ p ^ a := Nat.pow_le_pow_right (by omega) hka
    have hpos : 0 < p ^ k - 1 := by
      have hge : 2 ^ 1 ≤ p ^ k :=
        le_trans (Nat.pow_le_pow_left hp 1) (Nat.pow_le_pow_right (by omega) hk)
      omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  · push Not at hka
    let r := k - a
    have hr_lt : r < a := by omega
    have hk_eq : k = r + a := by omega
    have hrel : p ^ k - 1 + (p ^ r + 1) = p ^ r * (p ^ a + 1) := by
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      have hmul : p ^ k = p ^ r * p ^ a := by rw [hk_eq, pow_add]
      have hdist : p ^ r * (p ^ a + 1) = p ^ r * p ^ a + p ^ r := by rw [mul_add, mul_one]
      omega
    have hdvd_sum : p ^ a + 1 ∣ (p ^ k - 1) + (p ^ r + 1) :=
      hrel ▸ dvd_mul_left (p ^ a + 1) (p ^ r)
    have hdvd_r : p ^ a + 1 ∣ p ^ r + 1 := (Nat.dvd_add_right hdvd).mp hdvd_sum
    have hlt_pow : p ^ r < p ^ a := Nat.pow_lt_pow_right hp hr_lt
    have hle := Nat.le_of_dvd (by positivity) hdvd_r
    omega

/-- For natural numbers `p ≥ 2` and `a > 0`, `2 * a` is the least positive exponent `k` such that
`p ^ a + 1 ∣ p ^ k - 1`. -/
theorem isLeast_pos_dvd_pow_sub_one_of_pow_add_one {p a : ℕ} (hp : 2 ≤ p) (ha : 0 < a) :
    IsLeast {k : ℕ | 0 < k ∧ p ^ a + 1 ∣ p ^ k - 1} (2 * a) :=
  ⟨⟨by positivity, pow_add_one_dvd_pow_two_mul_sub_one (by omega) a⟩,
    fun _ ⟨hk, hdvd⟩ ↦ two_mul_le_of_pow_add_one_dvd_pow_sub_one hp hk hdvd⟩

end Nat

/-! ### Transitive automorphisms, evaluation subgroups, and Short's irreducibility criterion -/

namespace MulAut

section TransitiveAutomorphisms

variable {V : Type*} [Group V]

/-- If an automorphism `T : MulAut V` of a group `V` acts transitively on `V \ {1}`, then any two
non-identity elements of `V` have the same order (extending
`MulAut.orderOf_eq_of_card_eq_succ`). -/
theorem orderOf_eq_of_transitive {T : MulAut V}
    (htrans : ∀ x y : V, x ≠ 1 → y ≠ 1 → ∃ n : ℕ, (T ^ n) x = y)
    {x y : V} (hx : x ≠ 1) (hy : y ≠ 1) :
    orderOf x = orderOf y := by
  obtain ⟨n, rfl⟩ := htrans x y hx hy
  exact ((T ^ n).orderOf_eq x).symm

/-- Any two maps `f, g : V → V` fixing `1`, commuting with an automorphism `T` that acts
transitively on `V \ {1}`, and agreeing at a non-identity point `v₀` agree on all of `V`. -/
theorem eq_of_comm_of_transitive {T : MulAut V} {v₀ : V} (hv₀ : v₀ ≠ 1)
    (htrans : ∀ x y : V, x ≠ 1 → y ≠ 1 → ∃ n : ℕ, (T ^ n) x = y)
    {f g : V → V} (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hf : ∀ x, f (T x) = T (f x)) (hg : ∀ x, g (T x) = T (g x))
    (heq0 : f v₀ = g v₀) (x : V) : f x = g x := by
  by_cases hx : x = 1
  · rw [hx, hf1, hg1]
  · obtain ⟨n, rfl⟩ := htrans v₀ x hv₀ hx
    have hpow : ∀ (h : V → V), (∀ y, h (T y) = T (h y)) → ∀ m : ℕ,
        h ((T ^ m) v₀) = (T ^ m) (h v₀) := by
      intro h hh m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', MulAut.mul_apply, hh, ih, ← MulAut.mul_apply, ← pow_succ']
    rw [hpow f hf n, hpow g hg n, heq0]

private theorem card_ne_one_eq_card_sub_one [Finite V] :
    Nat.card {x : V // x ≠ 1} = Nat.card V - 1 := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (· = (1 : V)), Fintype.card_unique (α := {x : V // x = 1})]

/-- If an automorphism `T : MulAut V` of a finite group `V` acts transitively on `V \ {1}` and
`v₀ : V` satisfies `v₀ ≠ 1`, then `orderOf T = Nat.card V - 1`. -/
theorem orderOf_eq_card_sub_one_of_transitive [Finite V] {T : MulAut V} {v₀ : V} (hv₀ : v₀ ≠ 1)
    (htrans : ∀ x y : V, x ≠ 1 → y ≠ 1 → ∃ n : ℕ, (T ^ n) x = y) :
    orderOf T = Nat.card V - 1 := by
  let : Fintype V := Fintype.ofFinite V
  classical
  have hord_pos : 0 < orderOf T := orderOf_pos T
  let orb : Fin (orderOf T) → {x : V // x ≠ 1} := fun i ↦
    ⟨(T ^ (i : ℕ)) v₀, fun h1 ↦ hv₀ (by simpa using congr_arg (T ^ (i : ℕ)).symm h1)⟩
  have hcomm_pow : ∀ (m : ℕ) (y : V), (T ^ m) (T y) = T ((T ^ m) y) := fun m y ↦ by
    have hmul : (T ^ m * T) y = (T * T ^ m) y := by rw [← pow_succ, ← pow_succ']
    exact hmul
  have horb_inj : Function.Injective orb := fun i j hij ↦ by
    have heq : (T ^ (i : ℕ)) v₀ = (T ^ (j : ℕ)) v₀ := Subtype.ext_iff.mp hij
    have hpow_eq : T ^ (i : ℕ) = T ^ (j : ℕ) := by
      ext x
      exact eq_of_comm_of_transitive hv₀ htrans (map_one _) (map_one _)
        (hcomm_pow i) (hcomm_pow j) heq x
    have hmod : (i : ℕ) % orderOf T = (j : ℕ) % orderOf T := pow_inj_mod.mp hpow_eq
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
    exact Fin.ext hmod
  have horb_surj : Function.Surjective orb := by
    rintro ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := htrans v₀ y hv₀ hy
    refine ⟨⟨n % orderOf T, Nat.mod_lt n hord_pos⟩, ?_⟩
    ext
    dsimp [orb]
    rw [pow_mod_orderOf]
  rw [← card_ne_one_eq_card_sub_one,
    ← Nat.card_congr (Equiv.ofBijective orb ⟨horb_inj, horb_surj⟩), Nat.card_fin]

/-- The stabilizer subgroup inside `Subgroup.zpowers T` preserving a subgroup `K : Subgroup V` of a
finite group `V`. -/
def zpowersStabilizer [Finite V] (T : MulAut V) (K : Subgroup V) :
    Subgroup (Subgroup.zpowers T) where
  carrier := {g : Subgroup.zpowers T | ∀ w ∈ K, g.val w ∈ K}
  one_mem' _ hw := hw
  mul_mem' {g₁ g₂} hg₁ hg₂ w hw := hg₁ (g₂.val w) (hg₂ w hw)
  inv_mem' {g} hg := by
    let : Fintype K := Fintype.ofFinite K
    let φ : K → K := fun w ↦ ⟨g.val w.val, hg w.val w.property⟩
    have hφ_inj : Function.Injective φ := fun w₁ w₂ h ↦
      Subtype.ext (g.val.injective (Subtype.ext_iff.mp h))
    have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
    intro w hw
    obtain ⟨u, hu⟩ := hφ_surj ⟨w, hw⟩
    have hgu : g.val u.val = w := Subtype.ext_iff.mp hu
    have hinv : g.val.symm w = u.val := by rw [← hgu, g.val.symm_apply_apply]
    exact hinv ▸ u.property

/-- Membership characterization for `MulAut.zpowersStabilizer`. -/
@[simp, grind =]
theorem mem_zpowersStabilizer_iff [Finite V] {T : MulAut V} {K : Subgroup V}
    {g : Subgroup.zpowers T} :
    g ∈ zpowersStabilizer T K ↔ ∀ w ∈ K, g.val w ∈ K := by rfl

private theorem zpowers_apply_comm {T : MulAut V} (g : Subgroup.zpowers T) (y : V) :
    g.val (T y) = T (g.val y) := by
  rcases g with ⟨_, m, rfl⟩
  exact DFunLike.congr_fun (Commute.zpow_self T m) y

end TransitiveAutomorphisms

section CommEvalSubgroup

variable {V : Type*} [CommGroup V]

/-- Subgroup of an abelian group `V` consisting of evaluations `f v₀` of endomorphisms `f : V →* V`
that commute with `T : MulAut V` and map a subgroup `K : Subgroup V` into itself. -/
def evalCommEndSubgroup (T : MulAut V) (K : Subgroup V) (v₀ : V) : Subgroup V where
  carrier := {x : V | ∃ f : V →* V, (∀ y, f (T y) = T (f y)) ∧ (∀ w ∈ K, f w ∈ K) ∧ f v₀ = x}
  one_mem' := ⟨1, fun _ ↦ (map_one T).symm, fun _ _ ↦ K.one_mem, rfl⟩
  mul_mem' := by
    rintro x₁ x₂ ⟨f₁, hf₁T, hf₁K, rfl⟩ ⟨f₂, hf₂T, hf₂K, rfl⟩
    refine ⟨f₁ * f₂, fun y ↦ by simp [hf₁T, hf₂T],
      fun w hw ↦ K.mul_mem (hf₁K w hw) (hf₂K w hw), rfl⟩
  inv_mem' := by
    rintro x ⟨f, hfT, hfK, rfl⟩
    refine ⟨f⁻¹, fun y ↦ by simp [hfT], fun w hw ↦ K.inv_mem (hfK w hw), rfl⟩

/-- Membership characterization for `MulAut.evalCommEndSubgroup`. -/
@[simp, grind =]
theorem mem_evalCommEndSubgroup_iff {T : MulAut V} {K : Subgroup V} {v₀ x : V} :
    x ∈ evalCommEndSubgroup T K v₀ ↔
      ∃ f : V →* V, (∀ y, f (T y) = T (f y)) ∧ (∀ w ∈ K, f w ∈ K) ∧ f v₀ = x := by rfl

/-- If `v₀ ∈ K`, then `MulAut.evalCommEndSubgroup T K v₀` is contained in `K`. -/
theorem evalCommEndSubgroup_le (T : MulAut V) {K : Subgroup V} {v₀ : V} (hv₀K : v₀ ∈ K) :
    evalCommEndSubgroup T K v₀ ≤ K := by
  rintro x ⟨f, -, hfK, rfl⟩
  exact hfK v₀ hv₀K

/-- The basepoint `v₀` belongs to `MulAut.evalCommEndSubgroup T K v₀` via `MonoidHom.id V`. -/
theorem mem_evalCommEndSubgroup_self (T : MulAut V) (K : Subgroup V) (v₀ : V) :
    v₀ ∈ evalCommEndSubgroup T K v₀ :=
  ⟨MonoidHom.id V, fun _ ↦ rfl, fun _ hw ↦ hw, rfl⟩

/-- When `V` is a finite abelian group, `v₀ ≠ 1`, and `T` acts transitively on `V \ {1}`,
evaluation at `v₀` gives a bijection between `MulAut.zpowersStabilizer T K` and the non-identity
elements of `MulAut.evalCommEndSubgroup T K v₀`. -/
noncomputable def zpowersStabilizerEquiv [Finite V]
    {T : MulAut V} {K : Subgroup V} {v₀ : V} (hv₀ : v₀ ≠ 1)
    (htrans : ∀ x y : V, x ≠ 1 → y ≠ 1 → ∃ n : ℕ, (T ^ n) x = y) :
    zpowersStabilizer T K ≃ {x : evalCommEndSubgroup T K v₀ // x ≠ 1} where
  toFun u :=
    ⟨⟨u.val.val v₀, u.val.val.toMonoidHom, zpowers_apply_comm u.val, u.property, rfl⟩,
      fun h1 ↦
        hv₀ (u.val.val.injective ((congr_arg Subtype.val h1).trans (map_one u.val.val).symm))⟩
  invFun x :=
    let hx2 : x.val.val ≠ 1 := fun h1 ↦ x.property (Subtype.ext h1)
    let n := (htrans v₀ x.val.val hv₀ hx2).choose
    ⟨⟨T ^ n, n, zpow_natCast T n⟩, fun w hw ↦ by
      rcases x.val.property with ⟨f, hfT, hfK, hfv₀⟩
      have hn : (T ^ n) v₀ = f v₀ :=
        (htrans v₀ x.val.val hv₀ hx2).choose_spec.trans hfv₀.symm
      have heq := eq_of_comm_of_transitive hv₀ htrans (map_one _) (map_one f)
        (zpowers_apply_comm ⟨T ^ n, n, zpow_natCast T n⟩) hfT hn w
      rw [heq]
      exact hfK w hw⟩
  left_inv u := by
    ext y
    let x : {x : evalCommEndSubgroup T K v₀ // x ≠ 1} :=
      ⟨⟨u.val.val v₀, u.val.val.toMonoidHom, zpowers_apply_comm u.val, u.property, rfl⟩,
        fun h1 ↦
          hv₀ (u.val.val.injective ((congr_arg Subtype.val h1).trans (map_one u.val.val).symm))⟩
    let hx2 : x.val.val ≠ 1 := fun h1 ↦ x.property (Subtype.ext h1)
    let n := (htrans v₀ x.val.val hv₀ hx2).choose
    have hn : (T ^ n) v₀ = u.val.val v₀ := (htrans v₀ x.val.val hv₀ hx2).choose_spec
    exact eq_of_comm_of_transitive hv₀ htrans (map_one _) (map_one _)
      (zpowers_apply_comm ⟨T ^ n, n, zpow_natCast T n⟩) (zpowers_apply_comm u.val) hn y
  right_inv x := by
    ext
    let hx2 : x.val.val ≠ 1 := fun h1 ↦ x.property (Subtype.ext h1)
    exact (htrans v₀ x.val.val hv₀ hx2).choose_spec

/-- Evaluating `MulAut.zpowersStabilizerEquiv` on `u` applies `u` to the basepoint `v₀`. -/
@[simp, grind =]
theorem zpowersStabilizerEquiv_apply_coe [Finite V]
    {T : MulAut V} {K : Subgroup V} {v₀ : V} (hv₀ : v₀ ≠ 1)
    (htrans : ∀ x y : V, x ≠ 1 → y ≠ 1 → ∃ n : ℕ, (T ^ n) x = y)
    (u : zpowersStabilizer T K) :
    ((zpowersStabilizerEquiv hv₀ htrans u : evalCommEndSubgroup T K v₀) : V) = u.val.val v₀ := by
      rfl

/-- Applying the inverse of `MulAut.zpowersStabilizerEquiv` at `x` to `v₀` recovers `x`. -/
@[simp, grind =]
theorem zpowersStabilizerEquiv_symm_apply_eval [Finite V]
    {T : MulAut V} {K : Subgroup V} {v₀ : V} (hv₀ : v₀ ≠ 1)
    (htrans : ∀ x y : V, x ≠ 1 → y ≠ 1 → ∃ n : ℕ, (T ^ n) x = y)
    (x : {x : evalCommEndSubgroup T K v₀ // x ≠ 1}) :
    (((zpowersStabilizerEquiv hv₀ htrans).symm x).val.val : MulAut V) v₀ = x.val.val :=
  congr_arg (fun y : {y : evalCommEndSubgroup T K v₀ // y ≠ 1} ↦ (y.val : V))
    ((zpowersStabilizerEquiv hv₀ htrans).apply_symm_apply x)

/-- Explicit power representation of `(MulAut.zpowersStabilizerEquiv hv₀ htrans).symm x`. -/
theorem zpowersStabilizerEquiv_symm_apply_coe [Finite V]
    {T : MulAut V} {K : Subgroup V} {v₀ : V} (hv₀ : v₀ ≠ 1)
    (htrans : ∀ x y : V, x ≠ 1 → y ≠ 1 → ∃ n : ℕ, (T ^ n) x = y)
    (x : {x : evalCommEndSubgroup T K v₀ // x ≠ 1}) :
    (((zpowersStabilizerEquiv hv₀ htrans).symm x).val.val : MulAut V) =
      T ^ (htrans v₀ x.val.val hv₀ (fun h1 ↦ x.property (Subtype.ext h1))).choose := by rfl

end CommEvalSubgroup

section ShortsCriterion

variable {V : Type*} [Group V]

/-- If a finite group `V` admits an automorphism acting transitively on `V \ {1}`, then two
distinct primes cannot both divide `Nat.card V`. -/
theorem not_dvd_card_of_prime_ne_of_transitive [Finite V] {T : MulAut V}
    (htrans : ∀ x y : V, x ≠ 1 → y ≠ 1 → ∃ n : ℕ, (T ^ n) x = y)
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqr : q ≠ r)
    (hqdvd : q ∣ Nat.card V) : ¬ r ∣ Nat.card V := fun hrdvd ↦ by
  have : Fact q.Prime := ⟨hq⟩; have : Fact r.Prime := ⟨hr⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q hqdvd
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' r hrdvd
  exact hqr (hx.symm.trans ((orderOf_eq_of_transitive htrans (orderOf_eq_prime_iff.mp hx).2
    (orderOf_eq_prime_iff.mp hy).2).trans hy))

/-- Every group `V` of prime-power cardinality `Nat.card V = p ^ m` admitting an automorphism
`T : MulAut V` that acts transitively on `V \ {1}` is commutative. -/
theorem mul_comm_of_transitive {p m : ℕ} [Fact p.Prime] (hcard : Nat.card V = p ^ m)
    {T : MulAut V} (htrans : ∀ x y : V, x ≠ 1 → y ≠ 1 → ∃ n : ℕ, (T ^ n) x = y) (x y : V) :
    x * y = y * x := by
  have hp : p.Prime := Fact.out
  have : Finite V := Nat.finite_of_card_ne_zero (hcard ▸ (pow_pos hp.pos m).ne')
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [Subsingleton.elim x y]
  · have hbot_lt : ⊥ < Subgroup.center V := (IsPGroup.of_card hcard).bot_lt_center
    obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ : ∃ z₀ ∈ Subgroup.center V, z₀ ≠ 1 := by
      by_contra hall; push Not at hall
      exact ne_of_lt hbot_lt (eq_bot_iff.mpr (fun z hz ↦ Subgroup.mem_bot.mpr (hall z hz))).symm
    have hx_center : x ∈ Subgroup.center V := by
      by_cases hx : x = 1
      · exact hx ▸ (Subgroup.center V).one_mem
      · obtain ⟨n, rfl⟩ := htrans z₀ x hz₀_ne hx
        rw [← Subgroup.map_center_eq (T ^ n)]; exact ⟨z₀, hz₀_mem, rfl⟩
    exact (Subgroup.mem_center_iff.mp hx_center y).symm

/-- In a group `V` of prime-power cardinality `Nat.card V = p ^ m` admitting an automorphism
`T : MulAut V` transitive on `V \ {1}`, every non-identity element `x ≠ 1` has order `p`. -/
theorem orderOf_eq_prime_of_transitive {p m : ℕ} [Fact p.Prime] (hcard : Nat.card V = p ^ m)
    {T : MulAut V} (htrans : ∀ x y : V, x ≠ 1 → y ≠ 1 → ∃ n : ℕ, (T ^ n) x = y)
    {x : V} (hx : x ≠ 1) : orderOf x = p := by
  have hp : p.Prime := Fact.out
  have : Finite V := Nat.finite_of_card_ne_zero (hcard ▸ (pow_pos hp.pos m).ne')
  have hm : m ≠ 0 := fun hm_eq ↦ by
    have hnt : Nontrivial V := ⟨⟨x, 1, hx⟩⟩
    have hgt : 1 < Nat.card V := Finite.one_lt_card
    rw [hcard, hm_eq, pow_zero] at hgt; omega
  have hdvd : p ∣ Nat.card V := hcard ▸ dvd_pow_self p hm
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p hdvd
  exact (orderOf_eq_of_transitive htrans hx (orderOf_eq_prime_iff.mp hy).2).trans hy

/-- If `T : G` has order `p ^ (2 * a) - 1` with `2 ≤ p` and `1 ≤ a`, then `T ^ (p ^ a - 1)` has
order `p ^ a + 1`. -/
theorem orderOf_pow_sub_one_of_orderOf_eq {G : Type*} [Group G] {p a : ℕ}
    (hp : 2 ≤ p) (ha : 1 ≤ a) {T : G} (hord : orderOf T = p ^ (2 * a) - 1) :
    orderOf (T ^ (p ^ a - 1)) = p ^ a + 1 := by
  have hpa_ge : 2 ≤ p ^ a :=
    le_trans (Nat.pow_le_pow_left hp 1) (Nat.pow_le_pow_right (by omega) ha)
  have hpa_pos : 0 < p ^ a - 1 := by omega
  have hmul : p ^ (2 * a) - 1 = (p ^ a - 1) * (p ^ a + 1) := by
    have hsq : p ^ (2 * a) - 1 = (p ^ a) ^ 2 - 1 ^ 2 := by rw [two_mul, pow_add, sq, sq, mul_one]
    rw [hsq, Nat.sq_sub_sq, mul_comm]
  rw [orderOf_pow' T hpa_pos.ne', hord, hmul, Nat.gcd_eq_right (dvd_mul_right _ _),
    Nat.mul_div_right _ hpa_pos]

/-- In a group `V` of cardinality `p ^ (2 * a)` (`1 ≤ a`, `p` prime), if `T : MulAut V` acts
transitively on `V \ {1}`, then every nontrivial subgroup `K ≤ V` invariant under `T ^ (p ^ a - 1)`
equals `⊤`. -/
theorem eq_top_of_pow_sub_one_invariant_of_transitive {p a : ℕ} [Fact p.Prime]
    (ha : 1 ≤ a) (hcard : Nat.card V = p ^ (2 * a)) {T : MulAut V}
    (htrans : ∀ x y : V, x ≠ 1 → y ≠ 1 → ∃ n : ℕ, (T ^ n) x = y)
    {K : Subgroup V} (hK_ne_bot : K ≠ ⊥)
    (hK_inv : K.map (T ^ (p ^ a - 1)).toMonoidHom ≤ K) :
    K = ⊤ := by
  have hp : p.Prime := Fact.out
  have : Finite V := Nat.finite_of_card_ne_zero (hcard ▸ (pow_pos hp.pos (2 * a)).ne')
  let : CommGroup V := { ‹Group V› with mul_comm := mul_comm_of_transitive hcard htrans }
  obtain ⟨v₀, hv₀K, hv₀⟩ : ∃ v₀ ∈ K, v₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hK_ne_bot (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx))
  let W := evalCommEndSubgroup T K v₀
  have hWK : W ≤ K := evalCommEndSubgroup_le T hv₀K
  have hv₀W : v₀ ∈ W := mem_evalCommEndSubgroup_self T K v₀
  obtain ⟨k, hk_le, hW_card⟩ :=
    (Nat.dvd_prime_pow hp).mp (hcard ▸ Subgroup.card_subgroup_dvd_card W)
  have hW_nt : Nontrivial W := ⟨⟨v₀, hv₀W⟩, 1, fun h ↦ hv₀ (congr_arg Subtype.val h)⟩
  have hW_gt : 1 < Nat.card W := Finite.one_lt_card
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero] at hW_card
    omega
  have hcard_stab : Nat.card (zpowersStabilizer T K) = p ^ k - 1 := by
    rw [Nat.card_congr (zpowersStabilizerEquiv hv₀ htrans), card_ne_one_eq_card_sub_one, hW_card]
  let S : zpowersStabilizer T K :=
    ⟨⟨T ^ (p ^ a - 1), (Subgroup.zpowers T).pow_mem (Subgroup.mem_zpowers T) (p ^ a - 1)⟩,
      fun w hw ↦ hK_inv ⟨w, hw, rfl⟩⟩
  have hord_T : orderOf T = p ^ (2 * a) - 1 := by
    rw [orderOf_eq_card_sub_one_of_transitive hv₀ htrans, hcard]
  have hord_S : orderOf S = p ^ a + 1 := by
    have h1 : orderOf S = orderOf S.val := Subgroup.orderOf_mk _ _
    have h2 : orderOf S.val = orderOf (T ^ (p ^ a - 1)) := Subgroup.orderOf_mk _ _
    rw [h1, h2, orderOf_pow_sub_one_of_orderOf_eq hp.two_le ha hord_T]
  have hdvd : p ^ a + 1 ∣ p ^ k - 1 := hord_S ▸ hcard_stab ▸ orderOf_dvd_natCard S
  have hk_eq : k = 2 * a :=
    le_antisymm hk_le (Nat.two_mul_le_of_pow_add_one_dvd_pow_sub_one hp.two_le hk_pos hdvd)
  have hW_top : W = ⊤ := Subgroup.eq_top_of_card_eq W (by rw [hW_card, hk_eq, hcard])
  exact top_le_iff.mp (hW_top ▸ hWK)

/-- **Short's irreducibility criterion**: let `G` be a group whose central quotient
`G ⧸ Subgroup.center G` has cardinality `p ^ (2 * a)` (`1 ≤ a`, `p` prime). If `σ : MulAut G` acts
transitively via `MulAut.quotientCenter σ` on the non-identity elements of `G ⧸ Subgroup.center G`,
then `σ ^ (p ^ a - 1)` acts irreducibly on `G ⧸ Subgroup.center G`. -/
theorem actsIrreduciblyOnQuotientCenter_pow_sub_one_of_transitive {G : Type*} [Group G]
    {p a : ℕ} [Fact p.Prime] (ha : 1 ≤ a)
    (hcard : Nat.card (G ⧸ Subgroup.center G) = p ^ (2 * a)) {σ : MulAut G}
    (htrans : ∀ x y : G ⧸ Subgroup.center G, x ≠ 1 → y ≠ 1 →
      ∃ n : ℕ, (quotientCenter σ ^ n) x = y) :
    (σ ^ (p ^ a - 1)).ActsIrreduciblyOnQuotientCenter := by
  have hp : p.Prime := Fact.out
  have h2a_pos : 0 < 2 * a := by positivity
  have : Finite (G ⧸ Subgroup.center G) :=
    Nat.finite_of_card_ne_zero (hcard ▸ (pow_pos hp.pos (2 * a)).ne')
  rw [actsIrreduciblyOnQuotientCenter_iff_quotientCenter]
  refine ⟨?_, fun K hK_ne_bot hK_inv ↦ ?_⟩
  · rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    exact Nat.one_lt_pow h2a_pos.ne' hp.one_lt
  · rw [map_pow] at hK_inv
    exact eq_top_of_pow_sub_one_invariant_of_transitive ha hcard htrans hK_ne_bot hK_inv

end ShortsCriterion

end MulAut

/-! ### Positive and negative irreducibility witnesses on the quaternion group $Q_8$ -/

namespace QuaternionGroup

/-- An element of `QuaternionGroup 2` ($Q_8$) belongs to the center if and only if it equals `a 0`
or `a 2`. -/
theorem mem_center_two_iff (x : QuaternionGroup 2) :
    x ∈ Subgroup.center (QuaternionGroup 2) ↔ x = a 0 ∨ x = a 2 := by
  rw [Subgroup.mem_center_iff]; revert x; decide

/-- The center of `QuaternionGroup 2` is a proper subgroup. -/
theorem center_two_ne_top : Subgroup.center (QuaternionGroup 2) ≠ ⊤ := by
  intro htop
  have hmem : (a 1 : QuaternionGroup 2) ∈ Subgroup.center (QuaternionGroup 2) :=
    htop ▸ Subgroup.mem_top _
  rw [mem_center_two_iff] at hmem; revert hmem; decide

/-- The center of `QuaternionGroup 2` has cardinality `2`. -/
theorem card_center_two : Nat.card (Subgroup.center (QuaternionGroup 2)) = 2 := by
  have hne : (a 2 : QuaternionGroup 2) ≠ a 0 := by decide
  refine (Nat.card_congr
    { toFun := fun z ↦ if z.val = a 0 then (0 : Fin 2) else 1
      invFun := fun i ↦ if i = 0 then ⟨a 0, (mem_center_two_iff _).mpr (Or.inl rfl)⟩
        else ⟨a 2, (mem_center_two_iff _).mpr (Or.inr rfl)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases (mem_center_two_iff x).mp hx with rfl | rfl
        · exact Subtype.ext rfl
        · apply Subtype.ext; simp only [hne, ↓reduceIte, one_ne_zero]
      right_inv := fun i ↦ by fin_cases i <;> decide }).trans (Nat.card_fin 2)

/-- Canonical surjective homomorphism from `QuaternionGroup 2` onto the multiplicative Klein
four-group `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
def toKleinFourHom :
    QuaternionGroup 2 →* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun
    | a i => (Multiplicative.ofAdd (i.val : ZMod 2), 1)
    | xa i => (Multiplicative.ofAdd (i.val : ZMod 2), Multiplicative.ofAdd 1)
  map_one' := by decide
  map_mul' := by decide

/-- Underlying function characterization of `QuaternionGroup.toKleinFourHom`. -/
theorem toKleinFourHom_def :
    (toKleinFourHom : QuaternionGroup 2 → Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = fun
      | a i => (Multiplicative.ofAdd (i.val : ZMod 2), 1)
      | xa i => (Multiplicative.ofAdd (i.val : ZMod 2), Multiplicative.ofAdd 1) := by rfl

/-- Evaluation of `QuaternionGroup.toKleinFourHom` on `a i`. -/
@[simp, grind =]
theorem toKleinFourHom_a (i : ZMod (2 * 2)) :
    toKleinFourHom (a i) = (Multiplicative.ofAdd (i.val : ZMod 2), 1) := by rfl

/-- Evaluation of `QuaternionGroup.toKleinFourHom` on `xa i`. -/
@[simp, grind =]
theorem toKleinFourHom_xa (i : ZMod (2 * 2)) :
    toKleinFourHom (xa i) = (Multiplicative.ofAdd (i.val : ZMod 2), Multiplicative.ofAdd 1) := by
  rfl

/-- `Subgroup.center (QuaternionGroup 2)` lies in the kernel of `QuaternionGroup.toKleinFourHom`. -/
theorem center_two_le_ker_toKleinFourHom :
    Subgroup.center (QuaternionGroup 2) ≤ toKleinFourHom.ker := by
  intro x hx; rw [MonoidHom.mem_ker]
  rcases (mem_center_two_iff x).mp hx with rfl | rfl <;> decide

/-- Explicit coset representatives in `QuaternionGroup 2` for elements of
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
def kleinFourCosetRep :
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → QuaternionGroup 2 :=
  fun p ↦ match (Multiplicative.toAdd p.1).val, (Multiplicative.toAdd p.2).val with
    | 0, 0 => a 0 | 1, 0 => a 1 | 0, 1 => xa 0 | _, _ => xa 1

/-- Canonical group isomorphism identifying the central quotient of `QuaternionGroup 2` with
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`. -/
def quotientCenterTwoMulEquiv :
    (QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun := QuotientGroup.lift (Subgroup.center (QuaternionGroup 2)) toKleinFourHom
    center_two_le_ker_toKleinFourHom
  invFun p := kleinFourCosetRep p
  left_inv q := by
    rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
    rw [QuotientGroup.lift_mk, QuotientGroup.eq, mem_center_two_iff]; revert g; decide
  right_inv p := by rw [QuotientGroup.lift_mk]; revert p; decide
  map_mul' := map_mul _

/-- Definition of `QuaternionGroup.quotientCenterTwoMulEquiv` via `QuotientGroup.lift` of
`QuaternionGroup.toKleinFourHom`. -/
theorem quotientCenterTwoMulEquiv_def :
    (quotientCenterTwoMulEquiv :
        QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2) →
          Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) =
      QuotientGroup.lift (Subgroup.center (QuaternionGroup 2)) toKleinFourHom
        center_two_le_ker_toKleinFourHom := by rfl

/-- Evaluating `QuaternionGroup.quotientCenterTwoMulEquiv` on the central coset of `g` yields
`QuaternionGroup.toKleinFourHom g`. -/
@[simp, grind =]
theorem quotientCenterTwoMulEquiv_apply_mk (g : QuaternionGroup 2) :
    quotientCenterTwoMulEquiv (g : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) =
      toKleinFourHom g := by rfl

/-- Evaluating `QuaternionGroup.quotientCenterTwoMulEquiv.symm` sends `p` to the central coset of
`QuaternionGroup.kleinFourCosetRep p`. -/
@[simp, grind =]
theorem quotientCenterTwoMulEquiv_symm_apply
    (p : Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :
    quotientCenterTwoMulEquiv.symm p =
      (kleinFourCosetRep p : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) := by rfl

/-- The central quotient `QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)` has cardinality
`4`. -/
theorem card_quotient_center_two :
    Nat.card (QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) = 4 := by
  rw [Nat.card_congr quotientCenterTwoMulEquiv.toEquiv]; simp

/-- The order-`3` automorphism of `QuaternionGroup 2` fixing `{a 0, a 2}` and cycling the
quaternion generators `a 1 ↦ xa 0 ↦ xa 3 ↦ a 1`. -/
def threeCycleAut : MulAut (QuaternionGroup 2) where
  toFun
    | a 0 => a 0 | a 1 => xa 0 | a 2 => a 2 | a 3 => xa 2
    | xa 0 => xa 3 | xa 1 => a 3 | xa 2 => xa 1 | xa 3 => a 1
  invFun
    | a 0 => a 0 | a 1 => xa 3 | a 2 => a 2 | a 3 => xa 1
    | xa 0 => a 1 | xa 1 => xa 2 | xa 2 => a 3 | xa 3 => xa 0
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- Explicit function formula for `QuaternionGroup.threeCycleAut`. -/
theorem threeCycleAut_def :
    (threeCycleAut : QuaternionGroup 2 → QuaternionGroup 2) = fun
      | a 0 => a 0 | a 1 => xa 0 | a 2 => a 2 | a 3 => xa 2
      | xa 0 => xa 3 | xa 1 => a 3 | xa 2 => xa 1 | xa 3 => a 1 := by rfl

/-- The automorphism `QuaternionGroup.threeCycleAut` has order `3`. -/
theorem orderOf_threeCycleAut : orderOf threeCycleAut = 3 := by
  refine orderOf_eq_prime ?_ ?_
  · ext x
    have h3 : ∀ y : QuaternionGroup 2,
        threeCycleAut (threeCycleAut (threeCycleAut y)) = y := by decide
    exact h3 x
  · intro h1
    have hval : threeCycleAut (a 1) = (1 : MulAut (QuaternionGroup 2)) (a 1) :=
      congr_arg (fun φ : MulAut (QuaternionGroup 2) ↦ φ (a 1)) h1
    revert hval; decide

/-- The induced automorphism `MulAut.quotientCenter QuaternionGroup.threeCycleAut` acts transitively
on the non-identity elements of `QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)`. -/
theorem transitive_quotientCenter_threeCycleAut :
    ∀ x y : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2),
      x ≠ 1 → y ≠ 1 → ∃ n : ℕ, (MulAut.quotientCenter threeCycleAut ^ n) x = y := by
  have hdec : ∀ p q : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
      p ≠ 1 → q ≠ 1 →
        ∃ n : Fin 3, toKleinFourHom ((threeCycleAut ^ (n : ℕ)) (kleinFourCosetRep p)) = q := by
    decide
  intro x y hx hy
  let p := quotientCenterTwoMulEquiv x
  let q := quotientCenterTwoMulEquiv y
  have hp : p ≠ 1 := fun h1 ↦ hx (quotientCenterTwoMulEquiv.injective (h1.trans (map_one _).symm))
  have hq : q ≠ 1 := fun h1 ↦ hy (quotientCenterTwoMulEquiv.injective (h1.trans (map_one _).symm))
  obtain ⟨n, hn⟩ := hdec p q hp hq
  refine ⟨n.val, quotientCenterTwoMulEquiv.injective ?_⟩
  have hx_eq :
      x = (kleinFourCosetRep p : QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)) :=
    (quotientCenterTwoMulEquiv.symm_apply_apply x).symm
  rw [hx_eq, MulAut.quotientCenter_pow_apply_mk, quotientCenterTwoMulEquiv_apply_mk]
  exact hn

/-- The order-`3` automorphism `QuaternionGroup.threeCycleAut` acts irreducibly on
`QuaternionGroup 2 ⧸ Subgroup.center (QuaternionGroup 2)` (instantiating Short's irreducibility
criterion `MulAut.actsIrreduciblyOnQuotientCenter_pow_sub_one_of_transitive` at `p = 2, a = 1`). -/
theorem actsIrreduciblyOnQuotientCenter_threeCycleAut :
    threeCycleAut.ActsIrreduciblyOnQuotientCenter := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using MulAut.actsIrreduciblyOnQuotientCenter_pow_sub_one_of_transitive
    (p := 2) (a := 1) le_rfl card_quotient_center_two transitive_quotientCenter_threeCycleAut

/-- The index-`2` cyclic subgroup `{a i | i : ZMod (2 * n)}` of `QuaternionGroup n`. -/
def cyclicSubgroup (n : ℕ) : Subgroup (QuaternionGroup n) where
  carrier := {x : QuaternionGroup n | ∃ i : ZMod (2 * n), x = a i}
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
  inv_mem' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨-i, inv_eq_of_mul_eq_one_right (by rw [a_mul_a, add_neg_cancel, a_zero])⟩

/-- Membership characterization for `QuaternionGroup.cyclicSubgroup`. -/
@[simp, grind =]
theorem mem_cyclicSubgroup_iff {n : ℕ} {x : QuaternionGroup n} :
    x ∈ cyclicSubgroup n ↔ ∃ i : ZMod (2 * n), x = a i := by rfl

/-- `Subgroup.center (QuaternionGroup 2)` is strictly contained in
`QuaternionGroup.cyclicSubgroup 2`. -/
theorem center_two_lt_cyclicSubgroup :
    Subgroup.center (QuaternionGroup 2) < cyclicSubgroup 2 := by
  refine lt_of_le_of_ne (fun x hx ↦ ?_) fun heq ↦ ?_
  · rcases (mem_center_two_iff x).mp hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  · have ha1 : (a 1 : QuaternionGroup 2) ∈ Subgroup.center (QuaternionGroup 2) := heq ▸ ⟨1, rfl⟩
    rw [mem_center_two_iff] at ha1; revert ha1; decide

/-- `QuaternionGroup.cyclicSubgroup 2` is a proper subgroup of `QuaternionGroup 2`. -/
theorem cyclicSubgroup_two_lt_top : cyclicSubgroup 2 < ⊤ := by
  refine lt_of_le_of_ne le_top fun htop ↦ ?_
  rcases (htop ▸ Subgroup.mem_top (xa 0) : (xa 0 : QuaternionGroup 2) ∈ cyclicSubgroup 2) with
    ⟨_, hi⟩
  cases hi

/-- Inner conjugation by `a 1 : QuaternionGroup 2` preserves `QuaternionGroup.cyclicSubgroup 2`. -/
theorem map_conj_a_one_cyclicSubgroup_two_le :
    (cyclicSubgroup 2).map (MulAut.conj (a 1 : QuaternionGroup 2)).toMonoidHom ≤
      cyclicSubgroup 2 := by
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have hai : ∀ j : ZMod 4, MulAut.conj (a 1 : QuaternionGroup 2) (a j) = a j := by decide
  exact ⟨i, hai i⟩

/-- Inner conjugation by `a 1 : QuaternionGroup 2` is a non-identity automorphism. -/
theorem conj_a_one_ne_one_two : MulAut.conj (a 1 : QuaternionGroup 2) ≠ 1 := by
  intro heq
  have hval : MulAut.conj (a 1 : QuaternionGroup 2) (xa 0) =
      (1 : MulAut (QuaternionGroup 2)) (xa 0) :=
    congr_arg (fun φ : MulAut (QuaternionGroup 2) ↦ φ (xa 0)) heq
  revert hval; decide

/-- Inner conjugation by `a 1 : QuaternionGroup 2` does not act irreducibly on the central quotient
because it preserves the proper intermediate subgroup `QuaternionGroup.cyclicSubgroup 2`. -/
theorem not_actsIrreduciblyOnQuotientCenter_conj_a_one :
    ¬ (MulAut.conj (a 1 : QuaternionGroup 2)).ActsIrreduciblyOnQuotientCenter :=
  fun hirr ↦ cyclicSubgroup_two_lt_top.ne
    (hirr.eq_top_of_center_lt center_two_lt_cyclicSubgroup map_conj_a_one_cyclicSubgroup_two_le)

end QuaternionGroup

namespace MulAut

/-- Positive `[Nontrivial]` witness: there exist a nontrivial group `G` and an automorphism
`α : MulAut G` acting irreducibly on `G ⧸ Subgroup.center G`. -/
theorem exists_nontrivial_actsIrreduciblyOnQuotientCenter :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (α : MulAut G),
      α.ActsIrreduciblyOnQuotientCenter :=
  ⟨QuaternionGroup 2, inferInstance, inferInstance, QuaternionGroup.threeCycleAut,
    QuaternionGroup.actsIrreduciblyOnQuotientCenter_threeCycleAut⟩

/-- Non-degenerate negative `[Nontrivial]` witness: there exist a nontrivial group `G` with
`Subgroup.center G ≠ ⊤` and a non-identity automorphism `α : MulAut G` (`α ≠ 1`) that does not act
irreducibly on `G ⧸ Subgroup.center G`. -/
theorem exists_nontrivial_center_ne_top_not_actsIrreduciblyOnQuotientCenter :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (_ : Subgroup.center G ≠ ⊤)
      (α : MulAut G) (_ : α ≠ 1),
      ¬ α.ActsIrreduciblyOnQuotientCenter :=
  ⟨QuaternionGroup 2, inferInstance, inferInstance, QuaternionGroup.center_two_ne_top,
    conj (QuaternionGroup.a 1), QuaternionGroup.conj_a_one_ne_one_two,
    QuaternionGroup.not_actsIrreduciblyOnQuotientCenter_conj_a_one⟩

end MulAut

end
