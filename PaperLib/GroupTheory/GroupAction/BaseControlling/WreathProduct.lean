module

public import PaperLib.GroupTheory.GroupAction.BaseControlling.Basic
public import Mathlib.Order.Setoid.Partition
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Distinguishing Numbers and Base Size of Wreath Products in Product Action

This module formalizes the distinguishing number $D(P)$ of a permutation subgroup
$P \le \mathrm{Sym}(\iota)$, proves $D(\mathrm{Sym}(\iota)) = |\iota|$, establishes the general
Bailey–Cameron wreath-product product-action base-size theorem under standard Lean axioms
(`b(G ≀ P) = min {l : Reg(G, l) ≥ D(P)}`), and deduces the character-theoretic wreath-product
base-size formula whenever $G$ admits a base-controlling homomorphism $\phi$ on a nontrivial finite
set $\Omega$ (`|\Omega| \ge 2`), together with the boundary counterexample when $|\Omega| = 1$.

## Main definitions

* `PaperLib.MulAction.IsDistinguishingPartition`: predicate that `𝒫 : Set (Set ι)` partitions `ι`
  into nonempty parts whose simultaneous setwise stabilizer in `P` is trivial.
* `PaperLib.MulAction.distinguishingNumber`: minimum number $D(P)$ of parts in a
  `P`-distinguishing partition of `ι`.
* `PaperLib.MulAction.wreathSubgroup`: subgroup `(ι → G) ⋊ P` of `TauCeti.WreathProduct G ι`
  realizing `G ≀ P` with its canonical product action on `ι → Ω`, canonically isomorphic to
  `TauCeti.PermSubgroupWreathProduct G ι P` via
  `PaperLib.MulAction.permSubgroupWreathProductMulEquiv`.
* `PaperLib.MulAction.wreathBaseSubgroup`: coordinatewise base subgroup `(ι → H) ⋊ ⊥` inside
  `TauCeti.WreathProduct G ι`.

## Main results

* `PaperLib.MulAction.isLeast_distinguishingNumber`: `PaperLib.MulAction.distinguishingNumber P`
  is the least cardinality of a `P`-distinguishing partition of finite `ι`.
* `PaperLib.MulAction.distinguishingNumber_top`: for the full symmetric group
  `⊤ ≤ Equiv.Perm ι`, `PaperLib.MulAction.distinguishingNumber ⊤ = Nat.card ι`.
* `PaperLib.MulAction.exists_isRegularTuple_wreathSubgroup_iff`: `wreathSubgroup G P` admits a
  regular `l`-tuple on `ι → Ω` iff `distinguishingNumber P ≤ regularOrbitCount G Ω l`.
* `PaperLib.MulAction.isLeast_regularOrbitCount_ge_distinguishingNumber_wreathBaseSize`:
  Bailey–Cameron formula `IsLeast {l : ℕ | distinguishingNumber P ≤ regularOrbitCount G Ω l}
  (baseSize ...)`.
* `PaperLib.MulAction.isLeast_characterPairing_ge_distinguishingNumber_wreathBaseSize`,
  `PaperLib.MulAction.baseSize_wreathSubgroup_eq_sInf_characterPairing`: character-theoretic formula
  for `b(G ≀ P)` when `G` admits a base-controlling homomorphism `ϕ` on `[Nontrivial Ω]`.
* `PaperLib.MulAction.wreath_subsingleton_omega_counterexample`: counterexample at
  `G = Equiv.Perm (Fin 1)`, `Ω = Fin 1`, `P = ⊤ ≤ Equiv.Perm (Fin 2)` showing `[Nontrivial Ω]`
  cannot be omitted when `|G| = 1`.

## References

* R. F. Bailey and P. J. Cameron, *Base size, metric dimension and other invariants of groups and
  graphs*, Bull. Lond. Math. Soc. (2011), `doi:10.1112/blms/bdq096`.
* M. O. Albertson and K. L. Collins, *Symmetry breaking in graphs*, Electron. J. Combin. 3(1)
  (1996), `doi:10.37236/1242`.
* M. Chan, *The distinguishing number of the direct product and wreath product action*,
  J. Algebraic Combin. (2006), `doi:10.1007/s10801-006-0006-7`.
* H. Wielandt, *Finite Permutation Groups*, Academic Press (1964), `ISBN 978-0-12-749650-4`.
* Coen del Valle, *A character theoretic formula for base size*, arXiv:2409.15153 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace MulAction

open TauCeti
open _root_.MulAction

section DistinguishingNumber

/-- A collection `S : Set (Set ι)` is a `P`-distinguishing partition of `ι` if `S` is a partition
of `ι` (`Setoid.IsPartition S`) and every `σ ∈ P` fixing each part `B ∈ S` setwise
(`(σ : Equiv.Perm ι) '' B = B`) is the identity. -/
def IsDistinguishingPartition {ι : Type*} (P : Subgroup (Equiv.Perm ι))
    (S : Set (Set ι)) : Prop :=
  Setoid.IsPartition S ∧ ∀ σ : P, (∀ B ∈ S, (σ : Equiv.Perm ι) '' B = B) → σ = 1

theorem isDistinguishingPartition_def {ι : Type*} (P : Subgroup (Equiv.Perm ι))
    (S : Set (Set ι)) :
    IsDistinguishingPartition P S =
      (Setoid.IsPartition S ∧ ∀ σ : P, (∀ B ∈ S, (σ : Equiv.Perm ι) '' B = B) → σ = 1) := by
  rfl

@[grind =]
theorem isDistinguishingPartition_iff {ι : Type*} {P : Subgroup (Equiv.Perm ι)}
    {S : Set (Set ι)} :
    IsDistinguishingPartition P S ↔
      Setoid.IsPartition S ∧ ∀ σ : P, (∀ B ∈ S, (σ : Equiv.Perm ι) '' B = B) → σ = 1 := by
  rfl

/-- Distinguishing number `D(P)` of `P ≤ Equiv.Perm ι`: the minimum number of parts in a finite
`P`-distinguishing partition of `ι`. -/
noncomputable def distinguishingNumber {ι : Type*} (P : Subgroup (Equiv.Perm ι)) : ℕ :=
  sInf {r : ℕ | ∃ S : Set (Set ι), IsDistinguishingPartition P S ∧ S.Finite ∧ S.ncard = r}

theorem distinguishingNumber_def {ι : Type*} (P : Subgroup (Equiv.Perm ι)) :
    distinguishingNumber P =
      sInf {r : ℕ | ∃ S : Set (Set ι), IsDistinguishingPartition P S ∧ S.Finite ∧ S.ncard = r} := by
  rfl

/-- The singleton partition `{{i} | i : ι}` is `P`-distinguishing for every `P ≤ Equiv.Perm ι`. -/
theorem isDistinguishingPartition_singletons {ι : Type*} (P : Subgroup (Equiv.Perm ι)) :
    IsDistinguishingPartition P (Set.range fun i : ι ↦ ({i} : Set ι)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩
    exact (Set.singleton_nonempty i).ne_empty hi
  · intro a
    refine ⟨{a}, ⟨⟨a, rfl⟩, Set.mem_singleton a⟩, ?_⟩
    rintro B ⟨⟨b, rfl⟩, hab⟩
    rw [Set.mem_singleton_iff.mp hab]
  · intro σ hσ
    apply Subtype.ext
    apply Equiv.ext
    intro i
    change (σ : Equiv.Perm ι) i = i
    have hi := hσ {i} ⟨i, rfl⟩
    rw [Set.image_singleton] at hi
    exact Set.singleton_eq_singleton_iff.mp hi

/-- On any finite carrier `ι`, the singleton partition witnesses a finite `P`-distinguishing
partition of cardinality `Nat.card ι`. -/
theorem exists_isDistinguishingPartition_natCard {ι : Type*} [Finite ι]
    (P : Subgroup (Equiv.Perm ι)) :
    ∃ S : Set (Set ι), IsDistinguishingPartition P S ∧ S.Finite ∧ S.ncard = Nat.card ι := by
  refine ⟨Set.range fun i : ι ↦ ({i} : Set ι), isDistinguishingPartition_singletons P,
    Set.finite_range _, ?_⟩
  have hinj : Function.Injective (fun i : ι ↦ ({i} : Set ι)) := fun _ _ h ↦
    Set.singleton_eq_singleton_iff.mp h
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]

/-- On any finite carrier `ι`, `distinguishingNumber P` is the least cardinality of a
`P`-distinguishing partition of `ι`. -/
theorem isLeast_distinguishingNumber {ι : Type*} [Finite ι] (P : Subgroup (Equiv.Perm ι)) :
    IsLeast {r : ℕ | ∃ S : Set (Set ι), IsDistinguishingPartition P S ∧ S.ncard = r}
      (distinguishingNumber P) := by
  have hset : {r : ℕ | ∃ S : Set (Set ι), IsDistinguishingPartition P S ∧ S.ncard = r} =
      {r : ℕ | ∃ S : Set (Set ι), IsDistinguishingPartition P S ∧ S.Finite ∧ S.ncard = r} := by
    ext r
    exact ⟨fun ⟨S, hP, hc⟩ ↦ ⟨S, hP, Set.toFinite S, hc⟩, fun ⟨S, hP, _, hc⟩ ↦ ⟨S, hP, hc⟩⟩
  rw [hset, distinguishingNumber_def]
  have hne : {r : ℕ |
      ∃ S : Set (Set ι), IsDistinguishingPartition P S ∧ S.Finite ∧ S.ncard = r}.Nonempty :=
    ⟨Nat.card ι, exists_isDistinguishingPartition_natCard P⟩
  exact ⟨Nat.sInf_mem hne, fun r hr ↦ Nat.sInf_le hr⟩

/-- Upper bound `D(P) ≤ |ι|` on a finite carrier `ι`. -/
theorem distinguishingNumber_le_natCard {ι : Type*} [Finite ι] (P : Subgroup (Equiv.Perm ι)) :
    distinguishingNumber P ≤ Nat.card ι := by
  obtain ⟨S, hP, _, hc⟩ := exists_isDistinguishingPartition_natCard P
  exact (isLeast_distinguishingNumber P).2 ⟨S, hP, hc⟩

/-- Monotonicity of `distinguishingNumber` with respect to subgroup inclusion `P ≤ Q`. -/
theorem distinguishingNumber_mono {ι : Type*} [Finite ι]
    {P Q : Subgroup (Equiv.Perm ι)} (hPQ : P ≤ Q) :
    distinguishingNumber P ≤ distinguishingNumber Q := by
  obtain ⟨S, ⟨hpart, hstab⟩, hcard⟩ := (isLeast_distinguishingNumber Q).1
  refine (isLeast_distinguishingNumber P).2 ⟨S, ⟨hpart, fun σ hσ ↦ ?_⟩, hcard⟩
  have hQ := hstab ⟨σ.val, hPQ σ.property⟩ hσ
  exact Subtype.ext (congr_arg (Subtype.val : Q → Equiv.Perm ι) hQ)

/-- The distinguishing number of the full symmetric group `⊤ ≤ Equiv.Perm ι` on a finite type `ι`
equals `Nat.card ι` (`D(S_r) = r`). -/
@[simp]
theorem distinguishingNumber_top (ι : Type*) [Finite ι] :
    distinguishingNumber (⊤ : Subgroup (Equiv.Perm ι)) = Nat.card ι := by
  apply le_antisymm (distinguishingNumber_le_natCard ⊤)
  obtain ⟨S, ⟨⟨hne_empty, huniq⟩, hstab⟩, hcard⟩ :=
    (isLeast_distinguishingNumber (⊤ : Subgroup (Equiv.Perm ι))).1
  -- Every part `B ∈ S` is a singleton `{x}`; otherwise swapping two distinct points in `B` fixes
  -- every part of `S` setwise and contradicts `hstab`.
  have hsing : ∀ B ∈ S, ∃ x : ι, B = {x} := by
    intro B hB
    have hB_ne : B.Nonempty := Set.ne_empty_iff_nonempty.mp fun h0 ↦ hne_empty (h0 ▸ hB)
    obtain ⟨x, hx⟩ := hB_ne
    refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦ ?_⟩⟩
    by_contra hyx
    classical
    let σ : Equiv.Perm ι := Equiv.swap x y
    have hfix : ∀ C ∈ S, σ '' C = C := by
      intro C hC
      ext z
      simp only [Set.mem_image]
      refine ⟨?_, fun hz ↦ ⟨σ⁻¹ z, ?_, by simp⟩⟩
      · rintro ⟨w, hw, rfl⟩
        by_cases hwx : w = x
        · subst hwx
          have hCB : C = B := (huniq w).unique ⟨hC, hw⟩ ⟨hB, hx⟩
          simpa [σ, hCB] using hy
        · by_cases hwy : w = y
          · subst hwy
            have hCB : C = B := (huniq w).unique ⟨hC, hw⟩ ⟨hB, hy⟩
            simpa [σ, hCB] using hx
          · simpa [σ, Equiv.swap_apply_of_ne_of_ne hwx hwy] using hw
      · change σ z ∈ C
        by_cases hzx : z = x
        · subst hzx
          have hCB : C = B := (huniq z).unique ⟨hC, hz⟩ ⟨hB, hx⟩
          simpa [σ, hCB] using hy
        · by_cases hzy : z = y
          · subst hzy
            have hCB : C = B := (huniq z).unique ⟨hC, hz⟩ ⟨hB, hy⟩
            simpa [σ, hCB] using hx
          · simpa [σ, Equiv.swap_apply_of_ne_of_ne hzx hzy] using hz
    have hσ1 := congr_arg Subtype.val (hstab ⟨σ, Subgroup.mem_top σ⟩ hfix)
    have hxy : σ x = x := Equiv.congr_fun hσ1 x
    exact hyx (by simpa [σ] using hxy)
  have hS_eq : S = Set.range fun i : ι ↦ ({i} : Set ι) := by
    ext B
    refine ⟨fun hB ↦ ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := hsing B hB
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨C, ⟨hC, hxC⟩, -⟩ := huniq x
      obtain ⟨y, rfl⟩ := hsing C hC
      rw [Set.mem_singleton_iff.mp hxC]
      exact hC
  have hinj : Function.Injective (fun i : ι ↦ ({i} : Set ι)) := fun _ _ h ↦
    Set.singleton_eq_singleton_iff.mp h
  rw [← hcard, hS_eq, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]

end DistinguishingNumber

section WreathProductAction

/-- Subgroup `(ι → G) ⋊ P` of `TauCeti.WreathProduct G ι` realizing `G ≀ P` with its canonical
product action on `ι → Ω`. -/
@[expose]
def wreathSubgroup (G : Type*) [Group G] {ι : Type*} (P : Subgroup (Equiv.Perm ι)) :
    Subgroup (WreathProduct G ι) :=
  P.comap SemidirectProduct.rightHom

theorem wreathSubgroup_def (G : Type*) [Group G] {ι : Type*} (P : Subgroup (Equiv.Perm ι)) :
    wreathSubgroup G P = P.comap SemidirectProduct.rightHom :=
  rfl

@[simp, grind =]
theorem mem_wreathSubgroup_iff {G ι : Type*} [Group G] {P : Subgroup (Equiv.Perm ι)}
    {w : WreathProduct G ι} :
    w ∈ wreathSubgroup G P ↔ w.right ∈ P :=
  Iff.rfl

@[simp]
theorem wreathSubgroup_top (G ι : Type*) [Group G] :
    wreathSubgroup G (⊤ : Subgroup (Equiv.Perm ι)) = ⊤ := by
  ext w
  simp

/-- Canonical isomorphism between `TauCeti.PermSubgroupWreathProduct G ι P` and
`wreathSubgroup G P`. -/
@[expose]
def permSubgroupWreathProductMulEquiv (G : Type*) [Group G] {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) :
    PermSubgroupWreathProduct G ι P ≃* wreathSubgroup G P where
  toFun w := ⟨⟨w.left, w.right.val⟩, w.right.property⟩
  invFun w := ⟨w.val.left, ⟨w.val.right, w.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := Subtype.ext <| by ext <;> simp [Subgroup.smul_def]

@[simp]
theorem permSubgroupWreathProductMulEquiv_apply_coe_left (G : Type*) [Group G] {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) (w : PermSubgroupWreathProduct G ι P) :
    ((permSubgroupWreathProductMulEquiv G P w : wreathSubgroup G P) : WreathProduct G ι).left =
      w.left :=
  rfl

@[simp]
theorem permSubgroupWreathProductMulEquiv_apply_coe_right (G : Type*) [Group G] {ι : Type*}
    (P : Subgroup (Equiv.Perm ι)) (w : PermSubgroupWreathProduct G ι P) :
    ((permSubgroupWreathProductMulEquiv G P w : wreathSubgroup G P) : WreathProduct G ι).right =
      w.right.val :=
  rfl

/-- Faithfulness of the product action of `wreathSubgroup G P` on `ι → Ω` whenever `Ω` has at least
two points and `G` acts faithfully on `Ω`. -/
instance instFaithfulSMulWreathSubgroup {G Ω ι : Type*} [Group G] [MulAction G Ω]
    [Nontrivial Ω] [FaithfulSMul G Ω] (P : Subgroup (Equiv.Perm ι)) :
    FaithfulSMul ↥(wreathSubgroup G P) (ι → Ω) where
  eq_of_smul_eq_smul h :=
    Subtype.ext (eq_of_smul_eq_smul (M := WreathProduct G ι) (α := ι → Ω) h)

/-- One-step multiplicative growth of regular orbits: appending an arbitrary point of `Ω` to a
regular `l`-tuple multiplies `regularOrbitCount G Ω l` by at least `Nat.card Ω`. -/
theorem natCard_mul_regularOrbitCount_le_succ (G Ω : Type*) [Group G] [MulAction G Ω] [Finite Ω]
    (l : ℕ) :
    Nat.card Ω * regularOrbitCount G Ω l ≤ regularOrbitCount G Ω (l + 1) := by
  classical
  cases nonempty_fintype Ω
  let R := regularOrbits G Ω l
  let _ : Fintype R := Fintype.ofFinite R
  have hex : ∀ r : R, ∃ f : Fin l → Ω, IsRegularTuple G f ∧ ⟦f⟧ = r.val := by
    rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | h f => exact ⟨f, (mk_mem_regularOrbits_iff f).mp hq, rfl⟩
  choose rep hrep_reg hrep_mk using hex
  let ψ : Ω × R → Fin (l + 1) → Ω := fun ⟨ω, r⟩ ↦ Fin.snoc (rep r) ω
  have hψ_reg : ∀ p : Ω × R, IsRegularTuple G (ψ p) := by
    rintro ⟨ω, r⟩
    refine (hrep_reg r).of_range_subset ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨j.castSucc, by simp [ψ]⟩
  have hdisj : Pairwise fun p₁ p₂ : Ω × R ↦ ∀ g : G, g • ψ p₁ ≠ ψ p₂ := by
    rintro ⟨ω₁, r₁⟩ ⟨ω₂, r₂⟩ hne g hg
    have hinit : g • rep r₁ = rep r₂ := by
      funext j
      simpa [ψ] using congr_fun hg j.castSucc
    have hr_eq : r₁ = r₂ := by
      apply Subtype.ext
      rw [← hrep_mk r₁, ← hrep_mk r₂]
      exact (Quotient.sound' (s₁ := orbitRel G (Fin l → Ω)) ⟨g, hinit⟩).symm
    subst hr_eq
    have hg1 : g = 1 :=
      (isRegularTuple_iff_forall_smul_eq G (rep r₁)).mp (hrep_reg r₁) g fun j ↦ congr_fun hinit j
    subst hg1
    have hω : ω₁ = ω₂ := by
      simpa [ψ] using congr_fun hg (Fin.last l)
    exact hne (Prod.ext hω rfl)
  let e : Fin (Fintype.card (Ω × R)) ≃ Ω × R := (Fintype.equivFin (Ω × R)).symm
  have hle := le_regularOrbitCount_of_pairwise_orbit_disjoint (G := G) (Ω := Ω)
    (f := fun i ↦ ψ (e i)) (fun i ↦ hψ_reg (e i)) (fun i₁ i₂ hi ↦ hdisj (e.injective.ne hi))
  simpa [Fintype.card_prod, regularOrbitCount_def, Nat.card_eq_fintype_card, R] using hle

/-- When `Ω` is finite and nontrivial and `G` acts faithfully on `Ω`, `regularOrbitCount G Ω l`
is unbounded as `l → ∞`. -/
theorem exists_le_regularOrbitCount {G Ω : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [Nontrivial Ω] [FaithfulSMul G Ω] (d : ℕ) :
    ∃ l : ℕ, d ≤ regularOrbitCount G Ω l := by
  have hcard2 : 2 ≤ Nat.card Ω := by
    cases nonempty_fintype Ω
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  obtain ⟨f₀, hf₀⟩ := exists_isRegularTuple_natCard (G := G) (Ω := Ω)
  have hpos₀ : 1 ≤ regularOrbitCount G Ω (Nat.card Ω) :=
    Nat.succ_le_of_lt ((regularOrbitCount_pos_iff (Nat.card Ω)).mpr ⟨f₀, hf₀⟩)
  have hind : ∀ t : ℕ, 2 ^ t ≤ regularOrbitCount G Ω (Nat.card Ω + t) := by
    intro t
    induction t with
    | zero => simpa using hpos₀
    | succ t ih =>
      calc
        2 ^ (t + 1) = 2 * 2 ^ t := by ring
        _ ≤ Nat.card Ω * regularOrbitCount G Ω (Nat.card Ω + t) := Nat.mul_le_mul hcard2 ih
        _ ≤ regularOrbitCount G Ω (Nat.card Ω + t + 1) :=
            natCard_mul_regularOrbitCount_le_succ G Ω (Nat.card Ω + t)
  refine ⟨Nat.card Ω + d, ?_⟩
  exact (Nat.lt_two_pow_self (n := d)).le.trans (hind d)

/-- Core Bailey–Cameron characterization: `wreathSubgroup G P` admits a regular `l`-tuple on
`ι → Ω` if and only if `distinguishingNumber P ≤ regularOrbitCount G Ω l`. -/
theorem exists_isRegularTuple_wreathSubgroup_iff {G Ω ι : Type*} [Group G] [MulAction G Ω]
    [Finite Ω] [Finite ι] (P : Subgroup (Equiv.Perm ι)) (l : ℕ) :
    (∃ x : Fin l → (ι → Ω), IsRegularTuple ↥(wreathSubgroup G P) x) ↔
      distinguishingNumber P ≤ regularOrbitCount G Ω l := by
  classical
  cases nonempty_fintype Ω
  cases nonempty_fintype ι
  by_cases hι : IsEmpty ι
  · have hD0 : distinguishingNumber P = 0 := by
      have hle := distinguishingNumber_le_natCard P
      have hc0 : Nat.card ι = 0 := by simp [Nat.card_eq_fintype_card]
      omega
    rw [hD0]
    simp only [Nat.zero_le, iff_true]
    refine ⟨fun _ i ↦ hι.elim i, ?_⟩
    rw [isRegularTuple_iff_forall_smul_eq]
    rintro ⟨⟨f, σ⟩, hσ⟩ _
    apply Subtype.ext
    apply SemidirectProduct.ext
    · funext i; exact hι.elim i
    · apply Equiv.ext; intro i; exact hι.elim i
  · rw [not_isEmpty_iff] at hι
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx_reg⟩
      let y : ι → Fin l → Ω := fun i j ↦ x j i
      -- Step 1: Every coordinate tuple `y i` is `G`-regular.
      have hy_reg : ∀ i : ι, IsRegularTuple G (y i) := by
        intro i
        rw [isRegularTuple_iff_forall_smul_eq]
        intro g hg
        let w : WreathProduct G ι := SemidirectProduct.inl (Pi.mulSingle i g)
        have hw_mem : w ∈ wreathSubgroup G P := by simp [w]
        have hw_fix : ∀ j : Fin l, (⟨w, hw_mem⟩ : ↥(wreathSubgroup G P)) • x j = x j := by
          intro j
          funext i'
          change (w • x j) i' = x j i'
          rw [WreathProduct.product_inl_mulSingle_smul]
          by_cases hii' : i' = i
          · subst hii'
            simpa [y] using hg j
          · simp [hii']
        have hw1 : (⟨w, hw_mem⟩ : ↥(wreathSubgroup G P)) = 1 :=
          (isRegularTuple_iff_forall_smul_eq _ x).mp hx_reg ⟨w, hw_mem⟩ hw_fix
        have hleft := congr_fun (congr_arg SemidirectProduct.left (congr_arg Subtype.val hw1)) i
        simpa [w] using hleft
      -- Step 2: Fibers of the regular-orbit coloring form a `P`-distinguishing partition of `ι`.
      let c : ι → regularOrbits G Ω l :=
        fun i ↦ ⟨⟦y i⟧, (mk_mem_regularOrbits_iff (y i)).mpr (hy_reg i)⟩
      let S : Set (Set ι) := Set.range fun r : Set.range c ↦ c ⁻¹' {r.val}
      have hpart : Setoid.IsPartition S := by
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨r, i, rfl⟩, hempty⟩
          dsimp only at hempty
          have hi_mem : i ∈ c ⁻¹' {c i} := rfl
          rw [hempty] at hi_mem
          exact hi_mem
        · intro i
          refine ⟨c ⁻¹' {c i}, ⟨⟨⟨c i, i, rfl⟩, rfl⟩, rfl⟩, ?_⟩
          rintro B ⟨⟨⟨r, i', rfl⟩, rfl⟩, hiB⟩
          have hci : c i = c i' := hiB
          rw [hci]
      have hdist : IsDistinguishingPartition P S := by
        refine ⟨hpart, fun σ hσ ↦ ?_⟩
        -- For each `i : ι`, `(σ : Equiv.Perm ι)⁻¹ i` lies in the same `c`-fiber as `i`.
        have hfib : ∀ i : ι, c ((σ : Equiv.Perm ι)⁻¹ i) = c i := by
          intro i
          have himg := hσ (c ⁻¹' {c i}) ⟨⟨c i, i, rfl⟩, rfl⟩
          have hi_in : i ∈ (σ : Equiv.Perm ι) '' (c ⁻¹' {c i}) := himg.symm ▸ rfl
          obtain ⟨j, hj, hσj⟩ := hi_in
          have hj_eq : j = (σ : Equiv.Perm ι)⁻¹ i := by
            simpa using congr_arg (⇑(σ : Equiv.Perm ι)⁻¹) hσj
          subst hj_eq
          exact hj
        have horb : ∀ i : ι, ∃ g : G, g • y ((σ : Equiv.Perm ι)⁻¹ i) = y i := by
          intro i
          have hmk : (⟦y ((σ : Equiv.Perm ι)⁻¹ i)⟧ : orbitRel.Quotient G (Fin l → Ω)) = ⟦y i⟧ :=
            congr_arg Subtype.val (hfib i)
          obtain ⟨g, hg⟩ := Quotient.exact' hmk.symm
          exact ⟨g, hg⟩
        choose f hf using horb
        let w : WreathProduct G ι := ⟨f, σ.val⟩
        have hw_mem : w ∈ wreathSubgroup G P := σ.property
        have hw_fix : ∀ j : Fin l, (⟨w, hw_mem⟩ : ↥(wreathSubgroup G P)) • x j = x j := by
          intro j
          funext i
          change f i • x j ((σ : Equiv.Perm ι)⁻¹ i) = x j i
          exact congr_fun (hf i) j
        have hw1 := (isRegularTuple_iff_forall_smul_eq _ x).mp hx_reg ⟨w, hw_mem⟩ hw_fix
        exact Subtype.ext (congr_arg SemidirectProduct.right (congr_arg Subtype.val hw1))
      have hcard_le : S.ncard ≤ regularOrbitCount G Ω l := by
        have h1 : S.ncard ≤ Nat.card (Set.range c) := by
          let _ : Fintype S := Fintype.ofFinite S
          let _ : Fintype (Set.range c) := Fintype.ofFinite _
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_surjective
            (fun r : Set.range c ↦ (⟨c ⁻¹' {r.val}, ⟨r, rfl⟩⟩ : S))
            fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩
        have h2 : Nat.card (Set.range c) ≤ regularOrbitCount G Ω l := by
          rw [regularOrbitCount_def]
          let _ : Fintype (regularOrbits G Ω l) := Fintype.ofFinite _
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        exact h1.trans h2
      exact ((isLeast_distinguishingNumber P).2 ⟨S, hdist, rfl⟩).trans hcard_le
    · intro hle
      obtain ⟨S, ⟨⟨_, huniq⟩, hstab⟩, hcard⟩ := (isLeast_distinguishingNumber P).1
      let _ : Fintype S := Fintype.ofFinite S
      let _ : Fintype (regularOrbits G Ω l) := Fintype.ofFinite _
      have hcard_le : Fintype.card S ≤ Fintype.card (regularOrbits G Ω l) := by
        have hc1 : Fintype.card S = distinguishingNumber P := by
          rw [← hcard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        have hc2 : Fintype.card (regularOrbits G Ω l) = regularOrbitCount G Ω l := by
          rw [regularOrbitCount_def, Nat.card_eq_fintype_card]
        omega
      obtain ⟨emb, hemb_inj⟩ := Function.Embedding.nonempty_of_card_le hcard_le
      have hex_rep : ∀ B : S, ∃ u : Fin l → Ω, IsRegularTuple G u ∧ ⟦u⟧ = (emb B).val := by
        intro B
        rcases emb B with ⟨q, hq⟩
        induction q using Quotient.inductionOn with
        | h u => exact ⟨u, (mk_mem_regularOrbits_iff u).mp hq, rfl⟩
      choose u hu_reg hu_mk using hex_rep
      have hex_part : ∀ i : ι, ∃ B : S, i ∈ B.val := fun i ↦ by
        obtain ⟨B, ⟨hB, hiB⟩, -⟩ := huniq i
        exact ⟨⟨B, hB⟩, hiB⟩
      choose partOf hpartOf using hex_part
      let x : Fin l → ι → Ω := fun j i ↦ u (partOf i) j
      refine ⟨x, ?_⟩
      rw [isRegularTuple_iff_forall_smul_eq]
      rintro ⟨⟨f, σ⟩, hσP⟩ hfix
      -- First show `partOf (σ⁻¹ i) = partOf i` for every `i : ι`, whence `σ = 1`.
      have hpart_eq : ∀ i : ι, partOf (σ⁻¹ i) = partOf i := by
        intro i
        have hsmul : f i • u (partOf (σ⁻¹ i)) = u (partOf i) := by
          funext j
          exact congr_fun (hfix j) i
        have hmk : (emb (partOf i)).val = (emb (partOf (σ⁻¹ i))).val := by
          rw [← hu_mk (partOf i), ← hu_mk (partOf (σ⁻¹ i))]
          exact Quotient.sound' ⟨f i, hsmul⟩
        exact hemb_inj (Subtype.ext hmk.symm)
      have hσ_fix_parts : ∀ B ∈ S, σ '' B = B := by
        intro B hB
        have hpart_characterize : ∀ i : ι, i ∈ B ↔ partOf i = ⟨B, hB⟩ := by
          intro i
          refine ⟨fun hiB ↦ Subtype.ext ?_, fun hpi ↦ ?_⟩
          · exact (huniq i).unique ⟨(partOf i).property, hpartOf i⟩ ⟨hB, hiB⟩
          · have h := hpartOf i
            rw [hpi] at h
            exact h
        ext i
        simp only [Set.mem_image]
        refine ⟨?_, fun hiB ↦ ⟨σ⁻¹ i, ?_, by simp⟩⟩
        · rintro ⟨j, hjB, rfl⟩
          rw [hpart_characterize] at hjB ⊢
          have h : partOf j = partOf (σ j) := by simpa using hpart_eq (σ j)
          exact h.symm.trans hjB
        · rw [hpart_characterize] at hiB ⊢
          exact (hpart_eq i).trans hiB
      have hσ1 : (⟨σ, hσP⟩ : P) = 1 := hstab ⟨σ, hσP⟩ hσ_fix_parts
      have hσ_id : σ = 1 := congr_arg Subtype.val hσ1
      subst hσ_id
      have hf1 : f = 1 := by
        funext i
        apply (isRegularTuple_iff_forall_smul_eq G (u (partOf i))).mp (hu_reg (partOf i)) (f i)
        intro j
        simpa [x] using congr_fun (hfix j) i
      subst hf1
      rfl

/-- Bailey–Cameron product-action base-size theorem (`IsLeast` form): when `Ω` is finite and
nontrivial and `G` acts faithfully on `Ω`, `baseSize ↥(wreathSubgroup G P) (ι → Ω)` is the least
`l : ℕ` such that `distinguishingNumber P ≤ regularOrbitCount G Ω l`. -/
theorem isLeast_regularOrbitCount_ge_distinguishingNumber_wreathBaseSize
    {G Ω ι : Type*} [Group G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω] [FaithfulSMul G Ω]
    [Finite ι] (P : Subgroup (Equiv.Perm ι)) :
    IsLeast {l : ℕ | distinguishingNumber P ≤ regularOrbitCount G Ω l}
      (baseSize ↥(wreathSubgroup G P) (ι → Ω)) := by
  have hset : {l : ℕ | distinguishingNumber P ≤ regularOrbitCount G Ω l} =
      {l : ℕ | ∃ x : Fin l → (ι → Ω), IsRegularTuple ↥(wreathSubgroup G P) x} := by
    ext l
    exact (exists_isRegularTuple_wreathSubgroup_iff P l).symm
  have hne : {l : ℕ | distinguishingNumber P ≤ regularOrbitCount G Ω l}.Nonempty :=
    exists_le_regularOrbitCount (distinguishingNumber P)
  have hmem : sInf {l : ℕ | distinguishingNumber P ≤ regularOrbitCount G Ω l} ∈
      {l : ℕ | distinguishingNumber P ≤ regularOrbitCount G Ω l} := Nat.sInf_mem hne
  have hbs : baseSize ↥(wreathSubgroup G P) (ι → Ω) =
      sInf {l : ℕ | distinguishingNumber P ≤ regularOrbitCount G Ω l} := by
    rw [baseSize_def, ← hset]
  rw [hbs]
  exact ⟨hmem, fun l hl ↦ Nat.sInf_le hl⟩

/-- Character-theoretic formula for the base size of `G ≀ P` (`IsLeast` form over `ℝ`): if `G` is a
finite group acting faithfully on a nontrivial finite set `Ω` (`|Ω| ≥ 2`) with base-controlling
homomorphism `ϕ`, and `P ≤ Equiv.Perm (Fin m)`, then `baseSize ↥(wreathSubgroup G P) (Fin m → Ω)` is
the least `l : ℕ` such that `D(P) ≤ ⟨ϕ, χ^l⟩`. -/
theorem isLeast_characterPairing_ge_distinguishingNumber_wreathBaseSize
    {G Ω : Type*} [Group G] [Fintype G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω]
    [FaithfulSMul G Ω] {ϕ : G →* ℤˣ} (hϕ : IsBaseControlling G Ω ϕ)
    {m : ℕ} (P : Subgroup (Equiv.Perm (Fin m))) :
    IsLeast {l : ℕ | (distinguishingNumber P : ℝ) ≤
      TauCeti.ClassFunction.characterPairing (pmOneClassFunction ℝ ϕ)
        (ClassFunction.pow (permClassFunction ℝ G Ω) l)}
      (baseSize ↥(wreathSubgroup G P) (Fin m → Ω)) := by
  have hset : {l : ℕ | (distinguishingNumber P : ℝ) ≤
      TauCeti.ClassFunction.characterPairing (pmOneClassFunction ℝ ϕ)
        (ClassFunction.pow (permClassFunction ℝ G Ω) l)} =
      {l : ℕ | distinguishingNumber P ≤ regularOrbitCount G Ω l} := by
    ext l
    simp [characterPairing_eq_regularOrbitCount ℝ hϕ l]
  rw [hset]
  exact isLeast_regularOrbitCount_ge_distinguishingNumber_wreathBaseSize P

/-- Complex `hermitianPairing` formulation of the wreath-product base-size theorem. -/
theorem isLeast_hermitianPairing_ge_distinguishingNumber_wreathBaseSize
    {G Ω : Type*} [Group G] [Fintype G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω]
    [FaithfulSMul G Ω] {ϕ : G →* ℤˣ} (hϕ : IsBaseControlling G Ω ϕ)
    {m : ℕ} (P : Subgroup (Equiv.Perm (Fin m))) :
    IsLeast {l : ℕ | ∃ r : ℕ, distinguishingNumber P ≤ r ∧
      ClassFunction.hermitianPairing (pmOneClassFunction ℂ ϕ)
        (ClassFunction.pow (permClassFunction ℂ G Ω) l) = (r : ℂ)}
      (baseSize ↥(wreathSubgroup G P) (Fin m → Ω)) := by
  have hset : {l : ℕ | ∃ r : ℕ, distinguishingNumber P ≤ r ∧
      ClassFunction.hermitianPairing (pmOneClassFunction ℂ ϕ)
        (ClassFunction.pow (permClassFunction ℂ G Ω) l) = (r : ℂ)} =
      {l : ℕ | distinguishingNumber P ≤ regularOrbitCount G Ω l} := by
    ext l
    simp only [Set.mem_ofPred_eq, hermitianPairing_eq_regularOrbitCount hϕ l, Nat.cast_inj]
    exact ⟨fun ⟨_, hr, heq⟩ ↦ heq ▸ hr, fun h ↦ ⟨_, h, rfl⟩⟩
  rw [hset]
  exact isLeast_regularOrbitCount_ge_distinguishingNumber_wreathBaseSize P

/-- Infimum formulation of the character-theoretic wreath-product base-size theorem. -/
theorem baseSize_wreathSubgroup_eq_sInf_characterPairing
    {G Ω : Type*} [Group G] [Fintype G] [MulAction G Ω] [Finite Ω] [Nontrivial Ω]
    [FaithfulSMul G Ω] {ϕ : G →* ℤˣ} (hϕ : IsBaseControlling G Ω ϕ)
    {m : ℕ} (P : Subgroup (Equiv.Perm (Fin m))) :
    baseSize ↥(wreathSubgroup G P) (Fin m → Ω) =
      sInf {l : ℕ | (distinguishingNumber P : ℝ) ≤
        TauCeti.ClassFunction.characterPairing (pmOneClassFunction ℝ ϕ)
          (ClassFunction.pow (permClassFunction ℝ G Ω) l)} :=
  (isLeast_characterPairing_ge_distinguishingNumber_wreathBaseSize hϕ P).csInf_eq.symm

/-- Whenever `G` is nontrivial and acts faithfully on `Ω`, `Ω` is automatically `Nontrivial`, so the
wreath-product base-size formula applies without separately assuming `[Nontrivial Ω]`. -/
theorem isLeast_characterPairing_ge_distinguishingNumber_of_nontrivial_group
    {G Ω : Type*} [Group G] [Fintype G] [Nontrivial G] [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω] {ϕ : G →* ℤˣ} (hϕ : IsBaseControlling G Ω ϕ)
    {m : ℕ} (P : Subgroup (Equiv.Perm (Fin m))) :
    IsLeast {l : ℕ | (distinguishingNumber P : ℝ) ≤
      TauCeti.ClassFunction.characterPairing (pmOneClassFunction ℝ ϕ)
        (ClassFunction.pow (permClassFunction ℝ G Ω) l)}
      (baseSize ↥(wreathSubgroup G P) (Fin m → Ω)) := by
  have _ : Nontrivial Ω := by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hnot : ¬ ∀ x : Ω, g • x = x := fun hall ↦
      hg (eq_of_smul_eq_smul (α := Ω) fun x ↦ by simp [hall x])
    push Not at hnot
    obtain ⟨x, hx⟩ := hnot
    exact ⟨⟨g • x, x, hx⟩⟩
  exact isLeast_characterPairing_ge_distinguishingNumber_wreathBaseSize hϕ P

/-- Boundary counterexample showing `[Nontrivial Ω]` cannot be dropped when `|G| = 1`: for
`G = Equiv.Perm (Fin 1)` acting faithfully on `Ω = Fin 1`, `ϕ = 1`, `m = 2`, and `P = ⊤`, `ϕ` is
base-controlling, yet `G ≀ P` has **no** regular tuple on `Fin 2 → Fin 1` and the set
`{l : ℕ | D(P) ≤ ⟨ϕ, χ^l⟩}` is empty. -/
theorem wreath_subsingleton_omega_counterexample :
    let G := Equiv.Perm (Fin 1)
    let Ω := Fin 1
    let ϕ : G →* ℤˣ := 1
    let P : Subgroup (Equiv.Perm (Fin 2)) := ⊤
    IsBaseControlling G Ω ϕ ∧
      {l : ℕ | ∃ x : Fin l → (Fin 2 → Ω), IsRegularTuple ↥(wreathSubgroup G P) x} = ∅ ∧
      {l : ℕ | (distinguishingNumber P : ℝ) ≤
        TauCeti.ClassFunction.characterPairing (pmOneClassFunction ℝ ϕ)
          (ClassFunction.pow (permClassFunction ℝ G Ω) l)} = ∅ := by
  dsimp only
  have hbc : IsBaseControlling (Equiv.Perm (Fin 1)) (Fin 1) 1 :=
    (subsingleton_orbit_diff_counterexample 0).1
  have hD : distinguishingNumber (⊤ : Subgroup (Equiv.Perm (Fin 2))) = 2 := by
    simp [distinguishingNumber_top]
  refine ⟨hbc, ?_, ?_⟩
  · ext l
    simp only [Set.mem_ofPred_eq, exists_isRegularTuple_wreathSubgroup_iff, hD,
      (subsingleton_orbit_diff_counterexample l).2.2.1, Set.mem_empty_iff_false, iff_false]
    omega
  · ext l
    simp only [Set.mem_ofPred_eq, characterPairing_eq_regularOrbitCount ℝ hbc l, hD,
      (subsingleton_orbit_diff_counterexample l).2.2.1, Set.mem_empty_iff_false, iff_false]
    norm_num

/-- Coordinatewise base subgroup `(ι → H) ⋊ ⊥` inside `WreathProduct G ι` associated to a subgroup
`H ≤ G`. -/
def wreathBaseSubgroup {G : Type*} [Group G] (H : Subgroup G) (ι : Type*) :
    Subgroup (WreathProduct G ι) :=
  (Subgroup.pi Set.univ fun _ : ι ↦ H).map SemidirectProduct.inl

theorem mem_wreathBaseSubgroup_iff {G ι : Type*} [Group G] {H : Subgroup G}
    {w : WreathProduct G ι} :
    w ∈ wreathBaseSubgroup H ι ↔ w.right = 1 ∧ ∀ i : ι, w.left i ∈ H := by
  simp only [wreathBaseSubgroup, Subgroup.mem_map, Subgroup.mem_pi, Set.mem_univ, forall_const]
  refine ⟨?_, fun ⟨hr, hl⟩ ↦ ⟨w.left, hl, SemidirectProduct.ext rfl hr.symm⟩⟩
  rintro ⟨f, hf, rfl⟩
  exact ⟨rfl, hf⟩

/-- On any nonempty index type `ι`, the product-action base size of `wreathBaseSubgroup H ι` on
`ι → Ω` equals `baseSize ↥H Ω`. -/
theorem baseSize_wreathBaseSubgroup_eq {G Ω ι : Type*} [Group G] [MulAction G Ω]
    [Nonempty ι] (H : Subgroup G) :
    baseSize ↥(wreathBaseSubgroup H ι) (ι → Ω) = baseSize ↥H Ω := by
  classical
  let i₀ : ι := Classical.arbitrary ι
  have hset :
      {l : ℕ | ∃ X : Fin l → ι → Ω, IsRegularTuple ↥(wreathBaseSubgroup H ι) X} =
      {l : ℕ | ∃ Y : Fin l → Ω, IsRegularTuple ↥H Y} := by
    ext l
    refine ⟨fun ⟨X, hX⟩ ↦ ⟨fun j ↦ X j i₀, ?_⟩, fun ⟨Y, hY⟩ ↦ ⟨fun j _ ↦ Y j, ?_⟩⟩
    · rw [isRegularTuple_iff_forall_smul_eq]
      intro σ hσ
      let f : ι → G := Pi.mulSingle (M := fun _ : ι ↦ G) i₀ σ.val
      let w : WreathProduct G ι := SemidirectProduct.inl f
      have hw_mem : w ∈ wreathBaseSubgroup H ι := by
        rw [mem_wreathBaseSubgroup_iff]
        refine ⟨rfl, fun i ↦ ?_⟩
        by_cases hii₀ : i = i₀
        · subst hii₀; simp [w, f, σ.property]
        · simp [w, f, hii₀, H.one_mem]
      have hw_fix : ∀ j : Fin l, (⟨w, hw_mem⟩ : ↥(wreathBaseSubgroup H ι)) • X j = X j := by
        intro j
        funext i
        change (w • X j) i = X j i
        dsimp only [w, f]
        rw [WreathProduct.product_inl_mulSingle_smul]
        by_cases hii₀ : i = i₀
        · subst hii₀; rw [Function.update_self]; exact hσ j
        · simp [hii₀]
      have hw1 := (isRegularTuple_iff_forall_smul_eq _ X).mp hX ⟨w, hw_mem⟩ hw_fix
      have hleft := congr_fun (congr_arg SemidirectProduct.left (congr_arg Subtype.val hw1)) i₀
      exact Subtype.ext (by simpa [w, f] using hleft)
    · rw [isRegularTuple_iff_forall_smul_eq]
      rintro ⟨⟨f, τ⟩, hw_mem⟩ hfix
      have ⟨hτ1, hf_H⟩ := mem_wreathBaseSubgroup_iff.mp hw_mem
      dsimp only at hτ1 hf_H
      subst hτ1
      apply Subtype.ext
      refine SemidirectProduct.ext (funext fun i ↦ ?_) rfl
      have hfi_fix : ∀ j : Fin l, (⟨f i, hf_H i⟩ : ↥H) • Y j = Y j :=
        fun j ↦ congr_fun (hfix j) i
      exact congr_arg Subtype.val
        ((isRegularTuple_iff_forall_smul_eq _ Y).mp hY ⟨f i, hf_H i⟩ hfi_fix)
  rw [baseSize_def, baseSize_def, hset]

/-- Antitonicity of `baseSize` under subgroup inclusion `H ≤ K` whenever `K` admits a regular tuple
of length `baseSize ↥K Ω`. -/
theorem baseSize_antitone_subgroup {W Ω : Type*} [Group W] [MulAction W Ω]
    {H K : Subgroup W} (hHK : H ≤ K)
    (hne : ∃ f : Fin (baseSize ↥K Ω) → Ω, IsRegularTuple ↥K f) :
    baseSize ↥H Ω ≤ baseSize ↥K Ω := by
  obtain ⟨f, hfK⟩ := hne
  have hfH : IsRegularTuple ↥H f := by
    rw [isRegularTuple_iff_forall_smul_eq]
    intro h hh
    have hg1 := (isRegularTuple_iff_forall_smul_eq ↥K f).mp hfK ⟨h.val, hHK h.property⟩ hh
    exact Subtype.ext (congr_arg (Subtype.val : K → W) hg1)
  exact baseSize_le_of_isRegularTuple (G := ↥H) hfH

end WreathProductAction

end MulAction

end PaperLib
