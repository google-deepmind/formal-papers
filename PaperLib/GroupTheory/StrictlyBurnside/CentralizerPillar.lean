module

public import PaperLib.GroupTheory.Automorphism.SplittingAutomorphism
public import PaperLib.GroupTheory.StrictlyBurnside.Defs
public import PaperLib.Meta.Megatheorem

/-!
# Ivanov–Ol'shanskii Centralizer Theorem for Strictly Burnside $n$-Products

This module records the canonical Ivanov–Ol'shanskii centralizer `megatheorem` for indexed
strictly Burnside $n$-products `Monoid.CoprodI.StrictlyBurnsideProduct G n`, derives its
unconditional `@[megatheorem_corollary]` consequences for commutative, cyclic, and binary
factors, and proves (under standard Lean axioms) subsingleton base cases and hypothesis-sharpness
counterexamples:

1. **Base cases and hypothesis-sharpness counterexamples** (unmarked, zero `.megatheoremAx`
   dependencies):
   - `Monoid.CoprodI.StrictlyBurnsideProduct.centralizer_of_subsingleton`: for any `Subsingleton`
     index type `I`, the centralizer of `of (i := μ) X` lies in `(of (i := μ)).range`.
   - `Monoid.CoprodI.StrictlyBurnsideProduct.centralizer_unit_zmod_three`: concrete `[Nontrivial]`
     witness over `Unit` with factor `Multiplicative (ZMod 3)` and exponent `10 ^ 10 + 1`.
   - `Monoid.CoprodI.StrictlyBurnsideProduct.exists_centralizer_not_le_range_of_one`: sharpness
     counterexample dropping `10 ^ 10 < n` (at `n = 1` over `Bool` with `Multiplicative (ZMod 3)`).
   - `Monoid.CoprodI.StrictlyBurnsideProduct.exists_centralizer_not_le_range_of_even`: sharpness
     counterexample dropping `Odd n` and `PaperLib.Group.HasNoInvolutions` (at `n = 10 ^ 10 + 2`
     over `Bool` with `Multiplicative (ZMod 2)`).
2. **Canonical proved `megatheorem`**:
   - `Monoid.CoprodI.ivanovOlshanskii_centralizer_strictlyBurnsideProduct`: for every odd
     $n > 10^{10}$ and every family $(G_\mu)_{\mu \in I}$ of involution-free groups, the
     centralizer of any nontrivial factor element `of (i := μ) X` ($X \neq 1$) lies in
     `(of (i := μ)).range`.
3. **Unconditional `@[megatheorem_corollary]` consequences**:
   - Exact equality with `(of (i := μ)).range` for commutative factors and with
     `Subgroup.zpowers (of (i := μ) g₀)` for cyclic factors.
   - Binary centralizer containment and commutative/cyclic equalities in
     `Monoid.Coprod.StrictlyBurnsideProduct A B n` for both `inl` and `inr`.

## Main declarations

- `Monoid.CoprodI.StrictlyBurnsideProduct.centralizer_of_subsingleton`,
  `Monoid.CoprodI.StrictlyBurnsideProduct.centralizer_unit_zmod_three`,
  `Monoid.CoprodI.StrictlyBurnsideProduct.exists_centralizer_not_le_range_of_one`,
  `Monoid.CoprodI.StrictlyBurnsideProduct.exists_centralizer_not_le_range_of_even`: under standard
  Lean axioms
  base cases and hypothesis-sharpness counterexamples.
- `Monoid.CoprodI.ivanovOlshanskii_centralizer_strictlyBurnsideProduct`: canonical
  Ivanov–Ol'shanskii centralizer `megatheorem`.
- `Monoid.CoprodI.StrictlyBurnsideProduct.centralizer_of_eq_range_of_isMulCommutative`,
  `Monoid.CoprodI.StrictlyBurnsideProduct.centralizer_of_eq_zpowers`: indexed commutative and
  cyclic `@[megatheorem_corollary]` consequences.
- `Monoid.Coprod.StrictlyBurnsideProduct.centralizer_inl_le`,
  `Monoid.Coprod.StrictlyBurnsideProduct.centralizer_inr_le`,
  `Monoid.Coprod.StrictlyBurnsideProduct.centralizer_inl_eq_range_of_isMulCommutative`,
  `Monoid.Coprod.StrictlyBurnsideProduct.centralizer_inr_eq_range_of_isMulCommutative`,
  `Monoid.Coprod.StrictlyBurnsideProduct.centralizer_inl_eq_zpowers`,
  `Monoid.Coprod.StrictlyBurnsideProduct.centralizer_inr_eq_zpowers`: binary
  `@[megatheorem_corollary]` consequences.

## References

* V. S. Atabekyan, *Regular automorphisms of periodic $p'$-groups need not be splitting*,
  arXiv:2610.15360 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

private lemma isMulCommutative_of_zpowers_eq_top {G : Type*} [Group G] {g₀ : G}
    (hg₀ : Subgroup.zpowers g₀ = ⊤) : IsMulCommutative G :=
  IsMulCommutative.of_comm fun a b ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ ▸ Subgroup.mem_top a)
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ ▸ Subgroup.mem_top b)
    exact zpow_mul_comm g₀ k m

namespace Monoid.CoprodI

namespace StrictlyBurnsideProduct

/-! ### 1. Base Cases and Hypothesis-Sharpness Counterexamples (Standard Axioms) -/

section BaseCasesAndSharpness

/-- Base case under standard Lean axioms: when the index type `I` is a `Subsingleton`, every
factor embedding `of (i := μ) : G μ →* StrictlyBurnsideProduct G n` is surjective, so the
centralizer of `of (i := μ) X` lies in `(of (i := μ)).range`. -/
theorem centralizer_of_subsingleton {I : Type*} (G : I → Type*) [∀ i, Group (G i)]
    [Subsingleton I] (n : ℕ) (μ : I) (X : G μ) :
    Subgroup.centralizer {of (G := G) (n := n) (i := μ) X} ≤
      (of : G μ →* StrictlyBurnsideProduct G n).range := by
  intro y _
  obtain ⟨g, hg⟩ := (ofEquivOfSubsingleton G n μ).surjective y
  exact ⟨g, by simpa only [ofEquivOfSubsingleton_apply] using hg⟩

/-- Concrete `[Nontrivial]` base-case witness under standard Lean axioms: over `Unit` with factor
`Multiplicative (ZMod 3)` and odd exponent `10 ^ 10 + 1 > 10 ^ 10`, all hypotheses of the
Ivanov–Ol'shanskii centralizer theorem hold and the centralizer of `of (i := ()) (ofAdd 1)` lies
in `(of (i := ())).range`. -/
theorem centralizer_unit_zmod_three :
    Nontrivial
        (StrictlyBurnsideProduct (fun _ : Unit ↦ Multiplicative (ZMod 3)) (10 ^ 10 + 1)) ∧
      Odd (10 ^ 10 + 1) ∧ 10 ^ 10 < 10 ^ 10 + 1 ∧
      (∀ _ : Unit, PaperLib.Group.HasNoInvolutions (Multiplicative (ZMod 3))) ∧
      Multiplicative.ofAdd (1 : ZMod 3) ≠ 1 ∧
      Subgroup.centralizer
          {of (G := fun _ : Unit ↦ Multiplicative (ZMod 3)) (n := 10 ^ 10 + 1) (i := ())
            (Multiplicative.ofAdd 1)} ≤
        (of (G := fun _ : Unit ↦ Multiplicative (ZMod 3)) (n := 10 ^ 10 + 1) (i := ())).range :=
  ⟨inferInstance,
    (by decide : Even (10 : ℕ)).pow_of_ne_zero (by decide) |>.add_one,
    Nat.lt_succ_self _,
    fun _ ↦ PaperLib.Group.hasNoInvolutions_multiplicative_zmod (by decide),
    fun h ↦ (by decide : (1 : ZMod 3) ≠ 0) (Multiplicative.ofAdd.injective h),
    centralizer_of_subsingleton _ _ () _⟩

/-- Sharpness counterexample under standard Lean axioms dropping `10 ^ 10 < n` while keeping
`Odd n` and `PaperLib.Group.HasNoInvolutions`: at `n = 1` over `Bool` with factor
`Multiplicative (ZMod 3)`, `of (i := false) (ofAdd 1)` centralizes `of (i := true) (ofAdd 1)`
yet lies outside `(of (i := true)).range`. -/
theorem exists_centralizer_not_le_range_of_one :
    Odd (1 : ℕ) ∧
      (∀ _ : Bool, PaperLib.Group.HasNoInvolutions (Multiplicative (ZMod 3))) ∧
      ∃ (μ : Bool) (X : Multiplicative (ZMod 3)), X ≠ 1 ∧
        ¬ (Subgroup.centralizer
            {of (G := fun _ : Bool ↦ Multiplicative (ZMod 3)) (n := 1) (i := μ) X} ≤
          (of (G := fun _ : Bool ↦ Multiplicative (ZMod 3)) (n := 1) (i := μ)).range) := by
  refine ⟨odd_one, fun _ ↦ PaperLib.Group.hasNoInvolutions_multiplicative_zmod (by decide),
    true, Multiplicative.ofAdd 1,
    fun h ↦ (by decide : (1 : ZMod 3) ≠ 0) (Multiplicative.ofAdd.injective h), ?_⟩
  let G : Bool → Type := fun _ ↦ Multiplicative (ZMod 3)
  let x : StrictlyBurnsideProduct G 1 := of (i := true) (Multiplicative.ofAdd 1)
  let y : StrictlyBurnsideProduct G 1 := of (i := false) (Multiplicative.ofAdd 1)
  let e := equivPiOfOne G
  have hy_mem : y ∈ Subgroup.centralizer {x} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    apply e.injective
    ext b
    cases b
    · simp [e, x, y, equivPiOfOne_of_apply_same, equivPiOfOne_of_apply_of_ne]
    · simp [e, x, y, equivPiOfOne_of_apply_same, equivPiOfOne_of_apply_of_ne]
  intro hle
  obtain ⟨g, hg⟩ := hle hy_mem
  have hcoord := congrFun (congrArg e hg) false
  rw [equivPiOfOne_of_apply_of_ne _ (by decide), equivPiOfOne_of_apply_same] at hcoord
  exact (by decide : (1 : ZMod 3) ≠ 0) (Multiplicative.ofAdd.injective hcoord.symm)

private lemma not_centralizer_le_range_of_two_mul {k : ℕ} (hk : 0 < k) :
    ¬ (Subgroup.centralizer
        {of (G := fun _ : Bool ↦ Multiplicative (ZMod 2)) (n := 2 * k) (i := true)
          (Multiplicative.ofAdd 1)} ≤
      (of (G := fun _ : Bool ↦ Multiplicative (ZMod 2)) (n := 2 * k) (i := true)).range) := by
  let G : Bool → Type := fun _ ↦ Multiplicative (ZMod 2)
  let g₁ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg₁_sq : g₁ ^ 2 = 1 := Multiplicative.toAdd.injective (by decide)
  let a : StrictlyBurnsideProduct G (2 * k) := of (i := true) g₁
  let b : StrictlyBurnsideProduct G (2 * k) := of (i := false) g₁
  let z : StrictlyBurnsideProduct G (2 * k) := (a * b) ^ k
  have ha_sq : a ^ 2 = 1 := by rw [← map_pow, hg₁_sq, map_one]
  have hb_sq : b ^ 2 = 1 := by rw [← map_pow, hg₁_sq, map_one]
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa only [sq] using ha_sq)
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa only [sq] using hb_sq)
  have htopi_sq : (toPi (a * b)) ^ 2 = 1 := by
    ext t
    cases t
    · simp [a, b, toPi_of_apply_same, toPi_of_apply_of_ne, hg₁_sq]
    · simp [a, b, toPi_of_apply_same, toPi_of_apply_of_ne, hg₁_sq]
  have hpow_n : (a * b) ^ (2 * k) = 1 := by
    apply pow_eq_one_of_toPi_pow_eq_one
    rw [pow_mul, htopi_sq, one_pow]
  have hz_inv : z⁻¹ = z := by
    refine inv_eq_of_mul_eq_one_right ?_
    dsimp [z]
    rw [← pow_add, ← two_mul, hpow_n]
  have hconj_ab : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
    calc
      a * (a * b) * a⁻¹ = (a * a) * (b * a) := by rw [ha_inv]; simp only [mul_assoc]
      _ = b * a := by rw [← sq, ha_sq, one_mul]
      _ = (a * b)⁻¹ := by rw [mul_inv_rev, ha_inv, hb_inv]
  have hz_mem : z ∈ Subgroup.centralizer {a} := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hconj_z : a * z * a⁻¹ = z := by
      calc
        a * z * a⁻¹ = MulAut.conj a ((a * b) ^ k) := rfl
        _ = (MulAut.conj a (a * b)) ^ k := map_pow (MulAut.conj a) (a * b) k
        _ = ((a * b)⁻¹) ^ k := by rw [MulAut.conj_apply, hconj_ab]
        _ = z⁻¹ := by dsimp [z]; exact inv_pow (a * b) k
        _ = z := hz_inv
    exact eq_mul_inv_iff_mul_eq.mp hconj_z.symm
  intro hle
  obtain ⟨g, hg⟩ := hle hz_mem
  let φ := dihedralHomOfEven (n := 2 * k) (by omega) (even_two_mul k)
  have him := congrArg φ hg
  have hφz : φ z = DihedralGroup.r (k : ZMod (2 * k)) := by
    have hφab : φ (a * b) = DihedralGroup.r 1 := by
      rw [map_mul]
      change dihedralHomOfEven (n := 2 * k) (by omega) (even_two_mul k)
          (of (i := true) (Multiplicative.ofAdd 1)) *
        dihedralHomOfEven (n := 2 * k) (by omega) (even_two_mul k)
          (of (i := false) (Multiplicative.ofAdd 1)) = DihedralGroup.r 1
      rw [dihedralHomOfEven_of_true, dihedralHomOfEven_of_false, DihedralGroup.sr_mul_sr, sub_zero]
    rw [show z = (a * b) ^ k from rfl, map_pow, hφab, DihedralGroup.r_one_pow]
  rw [hφz] at him
  dsimp only [φ] at him
  rw [dihedralHomOfEven_of_apply] at him
  split_ifs at him with hg0
  · rw [DihedralGroup.one_def] at him
    have hk0 : (k : ZMod (2 * k)) = 0 := (DihedralGroup.r.inj him).symm
    have : NeZero (2 * k) := ⟨by omega⟩
    have hval : (k : ZMod (2 * k)).val = 0 := by rw [hk0, ZMod.val_zero]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
    omega
  · dsimp only [cond] at him
    cases him

/-- Sharpness counterexample under standard Lean axioms dropping `Odd n` and
`PaperLib.Group.HasNoInvolutions` while keeping `10 ^ 10 < n`: at `n = 10 ^ 10 + 2` over `Bool` with
factor `Multiplicative (ZMod 2)`, `(of true (ofAdd 1) * of false (ofAdd 1)) ^ (10 ^ 10 / 2 + 1)`
centralizes `of true (ofAdd 1)` yet lies outside `(of true).range`. -/
theorem exists_centralizer_not_le_range_of_even :
    10 ^ 10 < 10 ^ 10 + 2 ∧ Even (10 ^ 10 + 2) ∧
      ∃ (μ : Bool) (X : Multiplicative (ZMod 2)), X ≠ 1 ∧
        ¬ (Subgroup.centralizer
            {of (G := fun _ : Bool ↦ Multiplicative (ZMod 2)) (n := 10 ^ 10 + 2) (i := μ) X} ≤
          (of (G := fun _ : Bool ↦ Multiplicative (ZMod 2)) (n := 10 ^ 10 + 2)
            (i := μ)).range) := by
  have h10_even : (10 : ℕ) ^ 10 + 2 = 2 * (5 * 10 ^ 9 + 1) := by ring
  refine ⟨by omega, ⟨5 * 10 ^ 9 + 1, by omega⟩, true, Multiplicative.ofAdd 1,
    fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h), ?_⟩
  rw [h10_even]
  exact not_centralizer_le_range_of_two_mul (Nat.succ_pos _)

end BaseCasesAndSharpness

end StrictlyBurnsideProduct

/-! ### 2. Canonical Ivanov–Ol'shanskii Centralizer Megatheorem -/

section CanonicalMegatheorem

/-- **Ivanov–Ol'shanskii Centralizer Theorem for Strictly Burnside $n$-Products**
(Ivanov 1993, *Trans. Moscow Math. Soc.* 54, §3; Ol'shanskii 1991, *Geometry of Defining
Relations in Groups*, Ch. 11, §36, item 2, p. 403): for every odd integer $n > 10^{10}$ and
every family of groups $(G_\mu)_{\mu \in I}$ without involutions, the centralizer in
`Monoid.CoprodI.StrictlyBurnsideProduct G n` of any nontrivial factor element
`of (i := μ) X` ($X \ne 1$) lies in the canonical factor image `(of (i := μ)).range`. -/
megatheorem ivanovOlshanskii_centralizer_strictlyBurnsideProduct.{u, v}
    {I : Type u} (G : I → Type v) [∀ μ, Group (G μ)] {n : ℕ}
    (hn_odd : Odd n) (hn_gt : 10 ^ 10 < n) (hno : ∀ μ, PaperLib.Group.HasNoInvolutions (G μ))
    (μ : I) {X : G μ} (hX : X ≠ 1) :
    Subgroup.centralizer {StrictlyBurnsideProduct.of (G := G) (n := n) (i := μ) X} ≤
      (StrictlyBurnsideProduct.of (G := G) (n := n) (i := μ)).range

end CanonicalMegatheorem

/-! ### 3. Indexed Centralizer Corollaries -/

namespace StrictlyBurnsideProduct

section IndexedCorollaries

/-- If the factor `G μ` is commutative, then under the hypotheses of the Ivanov–Ol'shanskii
centralizer theorem the centralizer of `of (i := μ) X` ($X \neq 1$) in
`StrictlyBurnsideProduct G n` equals `(of (i := μ)).range`. -/
@[megatheorem_corollary]
theorem centralizer_of_eq_range_of_isMulCommutative {I : Type*} {G : I → Type*}
    [∀ μ, Group (G μ)] {n : ℕ} (hn_odd : Odd n) (hn_gt : 10 ^ 10 < n)
    (hno : ∀ μ, PaperLib.Group.HasNoInvolutions (G μ)) (μ : I) [IsMulCommutative (G μ)]
    {X : G μ} (hX : X ≠ 1) :
    Subgroup.centralizer {of (G := G) (n := n) (i := μ) X} =
      (of : G μ →* StrictlyBurnsideProduct G n).range := by
  refine le_antisymm
    (ivanovOlshanskii_centralizer_strictlyBurnsideProduct G hn_odd hn_gt hno μ hX) ?_
  rintro _ ⟨g, rfl⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact (show Commute g X from mul_comm' g X).map of

/-- If the factor `G μ` is cyclic generated by `g₀` (`Subgroup.zpowers g₀ = ⊤`), then under the
hypotheses of the Ivanov–Ol'shanskii centralizer theorem the centralizer of `of (i := μ) X`
($X \neq 1$) in `StrictlyBurnsideProduct G n` equals `Subgroup.zpowers (of (i := μ) g₀)`. -/
@[megatheorem_corollary]
theorem centralizer_of_eq_zpowers {I : Type*} {G : I → Type*} [∀ μ, Group (G μ)] {n : ℕ}
    (hn_odd : Odd n) (hn_gt : 10 ^ 10 < n) (hno : ∀ μ, PaperLib.Group.HasNoInvolutions (G μ))
    (μ : I) {g₀ : G μ} (hg₀ : Subgroup.zpowers g₀ = ⊤) {X : G μ} (hX : X ≠ 1) :
    Subgroup.centralizer {of (G := G) (n := n) (i := μ) X} =
      Subgroup.zpowers (of (G := G) (n := n) (i := μ) g₀) := by
  have hcomm : IsMulCommutative (G μ) := isMulCommutative_of_zpowers_eq_top hg₀
  rw [centralizer_of_eq_range_of_isMulCommutative hn_odd hn_gt hno μ hX,
    MonoidHom.range_eq_map, ← hg₀, MonoidHom.map_zpowers]

end IndexedCorollaries

end StrictlyBurnsideProduct

end Monoid.CoprodI

namespace Monoid.Coprod.StrictlyBurnsideProduct

open scoped Monoid.Coprod

/-! ### 4. Binary Centralizer Corollaries -/

section BinaryBridge

private theorem toProd_coprodCongr {A₁ A₂ B₁ B₂ : Type*}
    [Group A₁] [Group A₂] [Group B₁] [Group B₂]
    (eA : A₁ ≃* A₂) (eB : B₁ ≃* B₂) (x : A₁ ∗ B₁) :
    Coprod.toProd (MulEquiv.coprodCongr eA eB x) =
      (eA (Coprod.toProd x).1, eB (Coprod.toProd x).2) := by
  induction x using Coprod.induction_on with
  | inl a => simp
  | inr b => simp
  | mul x y ihx ihy =>
    simp only [map_mul, Prod.fst_mul, Prod.snd_mul, ihx, ihy, Prod.mk_mul_mk]

private theorem comap_coprodCongr_strictlyBurnsideRelSubgroup {A₁ A₂ B₁ B₂ : Type*}
    [Group A₁] [Group A₂] [Group B₁] [Group B₂]
    (eA : A₁ ≃* A₂) (eB : B₁ ≃* B₂) (n : ℕ) :
    (Coprod.strictlyBurnsideRelSubgroup A₂ B₂ n).comap
        (MulEquiv.coprodCongr eA eB).toMonoidHom =
      Coprod.strictlyBurnsideRelSubgroup A₁ B₁ n := by
  let e := MulEquiv.coprodCongr eA eB
  have hmem : ∀ z : A₁ ∗ B₁,
      e z ∈ Coprod.cartesianSubgroup A₂ B₂ ↔ z ∈ Coprod.cartesianSubgroup A₁ B₁ := fun z ↦ by
    rw [Coprod.mem_cartesianSubgroup_iff, Coprod.mem_cartesianSubgroup_iff,
      toProd_coprodCongr, Prod.ext_iff, Prod.ext_iff]
    simp
  rw [Coprod.strictlyBurnsideRelSubgroup_def, Coprod.strictlyBurnsideRelSubgroup_def,
    Subgroup.comap_equiv_eq_map_symm', MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨z, ⟨x, rfl, hx⟩, rfl⟩
    refine ⟨e.symm x, map_pow e.symm.toMonoidHom x n, ?_⟩
    rw [← hmem (e.symm x ^ n), ← map_pow e.symm x n, e.apply_symm_apply]
    exact hx
  · rintro ⟨x, rfl, hx⟩
    refine ⟨e.toMonoidHom (x ^ n), ⟨e.toMonoidHom x, map_pow e.toMonoidHom x n, ?_⟩,
      e.symm_apply_apply (x ^ n)⟩
    rw [← map_pow e.toMonoidHom x n, MulEquiv.coe_toMonoidHom]
    exact (hmem (x ^ n)).mpr hx

private def binaryCongr {A₁ A₂ B₁ B₂ : Type*}
    [Group A₁] [Group A₂] [Group B₁] [Group B₂]
    (eA : A₁ ≃* A₂) (eB : B₁ ≃* B₂) (n : ℕ) :
    StrictlyBurnsideProduct A₁ B₁ n ≃* StrictlyBurnsideProduct A₂ B₂ n :=
  QuotientGroup.congr
    (Coprod.strictlyBurnsideRelSubgroup A₁ B₁ n)
    (Coprod.strictlyBurnsideRelSubgroup A₂ B₂ n)
    (MulEquiv.coprodCongr eA eB)
    ((Subgroup.map_symm_eq_iff_map_eq _).mp <| by
      rw [Subgroup.map_equiv_eq_comap_symm, MulEquiv.symm_symm]
      exact comap_coprodCongr_strictlyBurnsideRelSubgroup eA eB n)

private theorem binaryCongr_inl {A₁ A₂ B₁ B₂ : Type*}
    [Group A₁] [Group A₂] [Group B₁] [Group B₂]
    (eA : A₁ ≃* A₂) (eB : B₁ ≃* B₂) (n : ℕ) (a : A₁) :
    binaryCongr eA eB n (inl a) = inl (eA a) :=
  rfl

private theorem binaryCongr_inr {A₁ A₂ B₁ B₂ : Type*}
    [Group A₁] [Group A₂] [Group B₁] [Group B₂]
    (eA : A₁ ≃* A₂) (eB : B₁ ≃* B₂) (n : ℕ) (b : B₁) :
    binaryCongr eA eB n (inr b) = inr (eB b) :=
  rfl

private def equivCoprodIULiftBool.{u, v} (A : Type u) (B : Type v) [Group A] [Group B] (n : ℕ) :
    StrictlyBurnsideProduct A B n ≃*
      CoprodI.StrictlyBurnsideProduct (fun t : Bool ↦ cond t (ULift.{v, u} A) (ULift.{u, v} B))
        n :=
  (binaryCongr MulEquiv.ulift.symm MulEquiv.ulift.symm n).trans
    (equivCoprodIBool (ULift.{v, u} A) (ULift.{u, v} B) n)

private theorem equivCoprodIULiftBool_inl.{u, v} {A : Type u} {B : Type v} [Group A] [Group B]
    (n : ℕ) (a : A) :
    equivCoprodIULiftBool A B n (inl a) =
      CoprodI.StrictlyBurnsideProduct.of (i := true) (ULift.up a) := by
  rw [equivCoprodIULiftBool, MulEquiv.trans_apply, binaryCongr_inl, equivCoprodIBool_inl]
  rfl

private theorem equivCoprodIULiftBool_inr.{u, v} {A : Type u} {B : Type v} [Group A] [Group B]
    (n : ℕ) (b : B) :
    equivCoprodIULiftBool A B n (inr b) =
      CoprodI.StrictlyBurnsideProduct.of (i := false) (ULift.up b) := by
  rw [equivCoprodIULiftBool, MulEquiv.trans_apply, binaryCongr_inr, equivCoprodIBool_inr]
  rfl

private theorem hasNoInvolutions_cond_ulift.{u, v} {A : Type u} {B : Type v} [Group A] [Group B]
    (hA : PaperLib.Group.HasNoInvolutions A) (hB : PaperLib.Group.HasNoInvolutions B) :
    ∀ t : Bool, PaperLib.Group.HasNoInvolutions (cond t (ULift.{v, u} A) (ULift.{u, v} B))
  | true => (PaperLib.Group.HasNoInvolutions.mulEquiv_iff MulEquiv.ulift.symm).mp hA
  | false => (PaperLib.Group.HasNoInvolutions.mulEquiv_iff MulEquiv.ulift.symm).mp hB

end BinaryBridge

section BinaryCorollaries

/-- Binary Ivanov–Ol'shanskii centralizer theorem (left factor): for odd $n > 10^{10}$ and
involution-free groups `A`, `B`, the centralizer of `inl a` ($a \neq 1$) in
`StrictlyBurnsideProduct A B n` is contained in `inl.range`. -/
@[megatheorem_corollary]
theorem centralizer_inl_le.{u, v} {A : Type u} {B : Type v} [Group A] [Group B] {n : ℕ}
    (hn_odd : Odd n) (hn_gt : 10 ^ 10 < n)
    (hA : PaperLib.Group.HasNoInvolutions A) (hB : PaperLib.Group.HasNoInvolutions B)
    {a : A} (ha : a ≠ 1) :
    Subgroup.centralizer {inl (A := A) (B := B) (n := n) a} ≤
      (inl : A →* StrictlyBurnsideProduct A B n).range := by
  intro z hz
  let e := equivCoprodIULiftBool A B n
  have hz' : e z ∈ Subgroup.centralizer
      {CoprodI.StrictlyBurnsideProduct.of
        (G := fun t : Bool ↦ cond t (ULift.{v, u} A) (ULift.{u, v} B)) (n := n)
        (i := true) (ULift.up a)} := by
    rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
    rw [← equivCoprodIULiftBool_inl]
    exact hz.map e
  have ha' : (ULift.up a : ULift.{v, u} A) ≠ 1 := fun h ↦ ha (congrArg ULift.down h)
  obtain ⟨⟨a'⟩, ha'⟩ :=
    CoprodI.ivanovOlshanskii_centralizer_strictlyBurnsideProduct
      (fun t : Bool ↦ cond t (ULift.{v, u} A) (ULift.{u, v} B)) hn_odd hn_gt
      (hasNoInvolutions_cond_ulift hA hB) true ha' hz'
  refine ⟨a', e.injective ?_⟩
  rw [equivCoprodIULiftBool_inl]
  exact ha'

/-- Binary Ivanov–Ol'shanskii centralizer theorem (right factor): for odd $n > 10^{10}$ and
involution-free groups `A`, `B`, the centralizer of `inr b` ($b \neq 1$) in
`StrictlyBurnsideProduct A B n` is contained in `inr.range`. -/
@[megatheorem_corollary]
theorem centralizer_inr_le.{u, v} {A : Type u} {B : Type v} [Group A] [Group B] {n : ℕ}
    (hn_odd : Odd n) (hn_gt : 10 ^ 10 < n)
    (hA : PaperLib.Group.HasNoInvolutions A) (hB : PaperLib.Group.HasNoInvolutions B)
    {b : B} (hb : b ≠ 1) :
    Subgroup.centralizer {inr (A := A) (B := B) (n := n) b} ≤
      (inr : B →* StrictlyBurnsideProduct A B n).range := by
  intro z hz
  let e := equivCoprodIULiftBool A B n
  have hz' : e z ∈ Subgroup.centralizer
      {CoprodI.StrictlyBurnsideProduct.of
        (G := fun t : Bool ↦ cond t (ULift.{v, u} A) (ULift.{u, v} B)) (n := n)
        (i := false) (ULift.up b)} := by
    rw [Subgroup.mem_centralizer_singleton_iff] at hz ⊢
    rw [← equivCoprodIULiftBool_inr]
    exact hz.map e
  have hb' : (ULift.up b : ULift.{u, v} B) ≠ 1 := fun h ↦ hb (congrArg ULift.down h)
  obtain ⟨⟨b'⟩, hb'⟩ :=
    CoprodI.ivanovOlshanskii_centralizer_strictlyBurnsideProduct
      (fun t : Bool ↦ cond t (ULift.{v, u} A) (ULift.{u, v} B)) hn_odd hn_gt
      (hasNoInvolutions_cond_ulift hA hB) false hb' hz'
  refine ⟨b', e.injective ?_⟩
  rw [equivCoprodIULiftBool_inr]
  exact hb'

/-- If `A` is commutative, then under the binary Ivanov–Ol'shanskii hypotheses the centralizer of
`inl a` ($a \neq 1$) in `StrictlyBurnsideProduct A B n` equals `inl.range`. -/
@[megatheorem_corollary]
theorem centralizer_inl_eq_range_of_isMulCommutative {A B : Type*} [Group A] [Group B] {n : ℕ}
    (hn_odd : Odd n) (hn_gt : 10 ^ 10 < n)
    (hA : PaperLib.Group.HasNoInvolutions A) (hB : PaperLib.Group.HasNoInvolutions B)
    [IsMulCommutative A] {a : A} (ha : a ≠ 1) :
    Subgroup.centralizer {inl (A := A) (B := B) (n := n) a} =
      (inl : A →* StrictlyBurnsideProduct A B n).range := by
  refine le_antisymm (centralizer_inl_le hn_odd hn_gt hA hB ha) ?_
  rintro _ ⟨a', rfl⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact (show Commute a' a from mul_comm' a' a).map inl

/-- If `B` is commutative, then under the binary Ivanov–Ol'shanskii hypotheses the centralizer of
`inr b` ($b \neq 1$) in `StrictlyBurnsideProduct A B n` equals `inr.range`. -/
@[megatheorem_corollary]
theorem centralizer_inr_eq_range_of_isMulCommutative {A B : Type*} [Group A] [Group B] {n : ℕ}
    (hn_odd : Odd n) (hn_gt : 10 ^ 10 < n)
    (hA : PaperLib.Group.HasNoInvolutions A) (hB : PaperLib.Group.HasNoInvolutions B)
    [IsMulCommutative B] {b : B} (hb : b ≠ 1) :
    Subgroup.centralizer {inr (A := A) (B := B) (n := n) b} =
      (inr : B →* StrictlyBurnsideProduct A B n).range := by
  refine le_antisymm (centralizer_inr_le hn_odd hn_gt hA hB hb) ?_
  rintro _ ⟨b', rfl⟩
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact (show Commute b' b from mul_comm' b' b).map inr

/-- If `A` is cyclic generated by `a₀` (`Subgroup.zpowers a₀ = ⊤`), then under the binary
Ivanov–Ol'shanskii hypotheses the centralizer of `inl a` ($a \neq 1$) in
`StrictlyBurnsideProduct A B n` equals `Subgroup.zpowers (inl a₀)`. -/
@[megatheorem_corollary]
theorem centralizer_inl_eq_zpowers {A B : Type*} [Group A] [Group B] {n : ℕ}
    (hn_odd : Odd n) (hn_gt : 10 ^ 10 < n)
    (hA : PaperLib.Group.HasNoInvolutions A) (hB : PaperLib.Group.HasNoInvolutions B)
    {a₀ : A} (ha₀ : Subgroup.zpowers a₀ = ⊤) {a : A} (ha : a ≠ 1) :
    Subgroup.centralizer {inl (A := A) (B := B) (n := n) a} =
      Subgroup.zpowers (inl (A := A) (B := B) (n := n) a₀) := by
  have hcomm : IsMulCommutative A := isMulCommutative_of_zpowers_eq_top ha₀
  rw [centralizer_inl_eq_range_of_isMulCommutative hn_odd hn_gt hA hB ha,
    MonoidHom.range_eq_map, ← ha₀, MonoidHom.map_zpowers]

/-- If `B` is cyclic generated by `b₀` (`Subgroup.zpowers b₀ = ⊤`), then under the binary
Ivanov–Ol'shanskii hypotheses the centralizer of `inr b` ($b \neq 1$) in
`StrictlyBurnsideProduct A B n` equals `Subgroup.zpowers (inr b₀)`. -/
@[megatheorem_corollary]
theorem centralizer_inr_eq_zpowers {A B : Type*} [Group A] [Group B] {n : ℕ}
    (hn_odd : Odd n) (hn_gt : 10 ^ 10 < n)
    (hA : PaperLib.Group.HasNoInvolutions A) (hB : PaperLib.Group.HasNoInvolutions B)
    {b₀ : B} (hb₀ : Subgroup.zpowers b₀ = ⊤) {b : B} (hb : b ≠ 1) :
    Subgroup.centralizer {inr (A := A) (B := B) (n := n) b} =
      Subgroup.zpowers (inr (A := A) (B := B) (n := n) b₀) := by
  have hcomm : IsMulCommutative B := isMulCommutative_of_zpowers_eq_top hb₀
  rw [centralizer_inr_eq_range_of_isMulCommutative hn_odd hn_gt hA hB hb,
    MonoidHom.range_eq_map, ← hb₀, MonoidHom.map_zpowers]

end BinaryCorollaries

end Monoid.Coprod.StrictlyBurnsideProduct
