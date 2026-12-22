module

public import PaperLib.RingTheory.GradedAlgebra.Veronese
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

/-!
# Veronese Graded Subalgebras and Homogeneous Localization Equivalences

For a commutative ring `R`, a commutative `R`-algebra `A` internally `ℕ`-graded by `R`-submodules
`𝒜 : ℕ → Submodule R A`, and `d : ℕ`, this module provides the `AlgebraicGeometry` compatibility
aliases `veroneseSubalgebra` and `veroneseGrading` (delegating to
`GradedAlgebra.veroneseSubalgebra` and `GradedAlgebra.veroneseGrading` from
`PaperLib.RingTheory.GradedAlgebra.Veronese`) together with the homogeneous localization
`R`-algebra isomorphisms `veroneseAwayAlgEquiv : A^{(d)}_{(g)} ≃ₐ[R] A_{(g)}` and
`veronesePowAwayAlgEquiv : A^{(d)}_{(f^d)} ≃ₐ[R] A_{(f)}`.

## Main declarations

* `AlgebraicGeometry.veroneseSubalgebra` and `AlgebraicGeometry.veroneseGrading`: transparent
  compatibility aliases for `GradedAlgebra.veroneseSubalgebra` and `GradedAlgebra.veroneseGrading`.
* `AlgebraicGeometry.mem_veroneseSubalgebra_iff`,
  `AlgebraicGeometry.mem_veroneseSubalgebra_of_mem_mul`, and
  `AlgebraicGeometry.mem_veroneseGrading_iff`: membership characterizations.
* `AlgebraicGeometry.veroneseAwayAlgHom` and `AlgebraicGeometry.veroneseAwayAlgEquiv`:
  inclusion homomorphism and `R`-algebra isomorphism `A^{(d)}_{(g)} ≃ₐ[R] A_{(g)}`.
* `AlgebraicGeometry.pow_mem_veroneseSubalgebra`, `AlgebraicGeometry.veronesePowElem`,
  `AlgebraicGeometry.mul_pow_pred_mem_graded`, and `AlgebraicGeometry.veronesePowAwayAlgEquiv`:
  degree-`m` Veronese power element `f^d` and the localization `R`-algebra isomorphism
  `ω_{f, d} : A^{(d)}_{(f^d)} ≃ₐ[R] A_{(f)}`.
-/

public section

open DirectSum HomogeneousLocalization

namespace AlgebraicGeometry

section VeroneseAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- Compatibility alias for `GradedAlgebra.veroneseSubalgebra`. -/
abbrev veroneseSubalgebra (d : ℕ) : Subalgebra R A :=
  GradedAlgebra.veroneseSubalgebra 𝒜 d

variable {𝒜} in
/-- Membership characterization for `AlgebraicGeometry.veroneseSubalgebra`, delegating to
`GradedAlgebra.mem_veroneseSubalgebra_iff`. -/
theorem mem_veroneseSubalgebra_iff {d : ℕ} {a : A} :
    a ∈ veroneseSubalgebra 𝒜 d ↔ ∀ m : ℕ, ¬ d ∣ m → (DirectSum.decompose 𝒜 a m : A) = 0 :=
  GradedAlgebra.mem_veroneseSubalgebra_iff 𝒜

variable {𝒜} in
/-- Every homogeneous element of degree `k * d` belongs to `AlgebraicGeometry.veroneseSubalgebra`,
delegating to `GradedAlgebra.mem_veroneseSubalgebra_of_mem_mul`. -/
theorem mem_veroneseSubalgebra_of_mem_mul {d k : ℕ} {x : A} (hx : x ∈ 𝒜 (k * d)) :
    x ∈ veroneseSubalgebra 𝒜 d :=
  GradedAlgebra.mem_veroneseSubalgebra_of_mem_mul 𝒜 hx

/-- Compatibility alias for `GradedAlgebra.veroneseGrading`. -/
abbrev veroneseGrading (d : ℕ) (k : ℕ) : Submodule R (veroneseSubalgebra 𝒜 d) :=
  GradedAlgebra.veroneseGrading 𝒜 d k

variable {𝒜} in
/-- Membership characterization for `AlgebraicGeometry.veroneseGrading`, delegating to
`GradedAlgebra.mem_veroneseGrading_iff`. -/
theorem mem_veroneseGrading_iff {d k : ℕ} {x : veroneseSubalgebra 𝒜 d} :
    x ∈ veroneseGrading 𝒜 d k ↔ (x : A) ∈ 𝒜 (k * d) :=
  GradedAlgebra.mem_veroneseGrading_iff

section Localization

variable {𝒜}

private def toVeroneseAwayNumDen {d : ℕ} {g : veroneseSubalgebra 𝒜 d}
    (c : NumDenSameDeg (veroneseGrading 𝒜 d) (Submonoid.powers g)) :
    NumDenSameDeg 𝒜 (Submonoid.powers (g : A)) where
  deg := c.deg * d
  num := ⟨(c.num.val : A), mem_veroneseGrading_iff.mp c.num.property⟩
  den := ⟨(c.den.val : A), mem_veroneseGrading_iff.mp c.den.property⟩
  den_mem := let ⟨n, hn⟩ := c.den_mem; ⟨n, by simpa using congrArg Subtype.val hn⟩

private noncomputable def toVeroneseAwayFun {d : ℕ} (g : veroneseSubalgebra 𝒜 d) :
    Away (veroneseGrading 𝒜 d) g → Away 𝒜 (g : A) :=
  Quotient.map' toVeroneseAwayNumDen fun c₁ c₂ h ↦ by
    change Localization.mk (c₁.num.val : A) ⟨(c₁.den.val : A), _⟩ =
      Localization.mk (c₂.num.val : A) ⟨(c₂.den.val : A), _⟩
    change Localization.mk c₁.num.val ⟨c₁.den.val, c₁.den_mem⟩ =
      Localization.mk c₂.num.val ⟨c₂.den.val, c₂.den_mem⟩ at h
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h ⊢
    obtain ⟨⟨_, m, rfl⟩, hu⟩ := h
    exact ⟨⟨(g : A) ^ m, m, rfl⟩, by simpa using congrArg Subtype.val hu⟩

private lemma val_toVeroneseAwayFun_mk {d : ℕ} (g : veroneseSubalgebra 𝒜 d)
    (c : NumDenSameDeg (veroneseGrading 𝒜 d) (Submonoid.powers g)) :
    (toVeroneseAwayFun g (HomogeneousLocalization.mk c)).val =
      Localization.mk (c.num.val : A) ⟨(c.den.val : A), (toVeroneseAwayNumDen c).den_mem⟩ := (rfl)

/-- Inclusion homomorphism `Away (veroneseGrading 𝒜 d) g →ₐ[R] Away 𝒜 (g : A)` on homogeneous
localizations away from `g : veroneseSubalgebra 𝒜 d`. -/
noncomputable def veroneseAwayAlgHom (d : ℕ) [NeZero d] (g : veroneseSubalgebra 𝒜 d) :
    Away (veroneseGrading 𝒜 d) g →ₐ[R] Away 𝒜 (g : A) where
  toFun := toVeroneseAwayFun g
  map_one' := val_injective _ <| by
    rw [← mk_one (𝒜 := veroneseGrading 𝒜 d), val_toVeroneseAwayFun_mk, val_one]
    exact Localization.mk_one
  map_mul' := Quotient.ind₂ fun _ _ ↦ val_injective _ <| by
    rw [← mk_mul, val_toVeroneseAwayFun_mk, val_mul, val_toVeroneseAwayFun_mk,
      val_toVeroneseAwayFun_mk, Localization.mk_mul]; rfl
  map_zero' := val_injective _ <| by
    rw [← mk_zero (𝒜 := veroneseGrading 𝒜 d), val_toVeroneseAwayFun_mk, val_zero]
    exact Localization.mk_zero _
  map_add' := Quotient.ind₂ fun _ _ ↦ val_injective _ <| by
    rw [← mk_add, val_toVeroneseAwayFun_mk, val_add, val_toVeroneseAwayFun_mk,
      val_toVeroneseAwayFun_mk, Localization.add_mk]; rfl
  commutes' r := val_injective _ <| by
    rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
      show fromZeroRingHom (veroneseGrading 𝒜 d) (Submonoid.powers g)
          (algebraMap R (veroneseGrading 𝒜 d 0) r) =
        HomogeneousLocalization.mk ⟨0, algebraMap R (veroneseGrading 𝒜 d 0) r, 1, one_mem _⟩
        from rfl, val_toVeroneseAwayFun_mk, val_algebraMap]
    exact (Localization.mk_one_eq_algebraMap _).trans
      (IsScalarTower.algebraMap_apply R A _ r).symm

/-- Action of `veroneseAwayAlgHom d g` on a homogeneous fraction `Away.mk`. -/
@[simp, grind =]
theorem veroneseAwayAlgHom_mk {d k : ℕ} [NeZero d] {g : veroneseSubalgebra 𝒜 d}
    (hg : g ∈ veroneseGrading 𝒜 d k) (n : ℕ) (b : veroneseSubalgebra 𝒜 d)
    (hb : b ∈ veroneseGrading 𝒜 d (n • k)) :
    veroneseAwayAlgHom d g (Away.mk (veroneseGrading 𝒜 d) hg n b hb) =
      Away.mk 𝒜 (mem_veroneseGrading_iff.mp hg) n (b : A)
        (by simpa [smul_eq_mul, mul_assoc] using mem_veroneseGrading_iff.mp hb) :=
  val_injective _ <| by rw [Away.mk, Away.val_mk]; rfl

/-- For `g ∈ veroneseGrading 𝒜 d k`, the inclusion `veroneseSubalgebra 𝒜 d ↪ A` induces an
`R`-algebra isomorphism `Away (veroneseGrading 𝒜 d) g ≃ₐ[R] Away 𝒜 (g : A)`. -/
noncomputable def veroneseAwayAlgEquiv {d k : ℕ} [NeZero d] {g : veroneseSubalgebra 𝒜 d}
    (hg : g ∈ veroneseGrading 𝒜 d k) :
    Away (veroneseGrading 𝒜 d) g ≃ₐ[R] Away 𝒜 (g : A) :=
  AlgEquiv.ofBijective (veroneseAwayAlgHom d g) ⟨fun z₁ z₂ hz ↦ by
    obtain ⟨c₁, rfl⟩ := mk_surjective z₁; obtain ⟨c₂, rfl⟩ := mk_surjective z₂
    have hval : (toVeroneseAwayFun g (HomogeneousLocalization.mk c₁)).val =
        (toVeroneseAwayFun g (HomogeneousLocalization.mk c₂)).val :=
      congrArg HomogeneousLocalization.val hz
    rw [val_toVeroneseAwayFun_mk, val_toVeroneseAwayFun_mk,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := hval
    exact val_injective _ <| by
      rw [val_mk, val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨⟨g ^ m, m, rfl⟩, Subtype.ext (by simpa using hm)⟩,
    fun w ↦ by
      obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 (mem_veroneseGrading_iff.mp hg) w
      have ha_deg : a ∈ 𝒜 ((n * k) * d) := by simpa [smul_eq_mul, mul_assoc] using ha
      exact ⟨Away.mk (veroneseGrading 𝒜 d) hg n ⟨a, mem_veroneseSubalgebra_of_mem_mul ha_deg⟩
        (mem_veroneseGrading_iff.mpr (by simpa [smul_eq_mul] using ha_deg)),
        veroneseAwayAlgHom_mk hg n _ _⟩⟩

/-- Forward evaluation of `veroneseAwayAlgEquiv hg` agrees with `veroneseAwayAlgHom d g`. -/
@[simp, grind =]
theorem veroneseAwayAlgEquiv_apply {d k : ℕ} [NeZero d] {g : veroneseSubalgebra 𝒜 d}
    (hg : g ∈ veroneseGrading 𝒜 d k) (z : Away (veroneseGrading 𝒜 d) g) :
    veroneseAwayAlgEquiv hg z = veroneseAwayAlgHom d g z := (rfl)

/-- Inverse action of `veroneseAwayAlgEquiv hg` on a homogeneous fraction `Away.mk`. -/
@[simp, grind =]
theorem veroneseAwayAlgEquiv_symm_mk {d k : ℕ} [NeZero d] {g : veroneseSubalgebra 𝒜 d}
    (hg : g ∈ veroneseGrading 𝒜 d k) (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • (k * d))) :
    (veroneseAwayAlgEquiv hg).symm (Away.mk 𝒜 (mem_veroneseGrading_iff.mp hg) n a ha) =
      Away.mk (veroneseGrading 𝒜 d) hg n
        ⟨a, mem_veroneseSubalgebra_of_mem_mul (k := n * k)
          (by simpa [smul_eq_mul, mul_assoc] using ha)⟩
        (mem_veroneseGrading_iff.mpr (by simpa [smul_eq_mul, mul_assoc] using ha)) :=
  (veroneseAwayAlgEquiv hg).injective <| by
    rw [AlgEquiv.apply_symm_apply, veroneseAwayAlgEquiv_apply, veroneseAwayAlgHom_mk]

/-- For `f ∈ 𝒜 m`, the `d`-th power `f ^ d` belongs to `veroneseSubalgebra 𝒜 d`. -/
theorem pow_mem_veroneseSubalgebra {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (d : ℕ) :
    f ^ d ∈ veroneseSubalgebra 𝒜 d :=
  mem_veroneseSubalgebra_of_mem_mul (k := m)
    (by simpa [smul_eq_mul, mul_comm] using SetLike.pow_mem_graded d hf)

/-- Bundled element `⟨f ^ d, pow_mem_veroneseSubalgebra hf d⟩ : veroneseSubalgebra 𝒜 d`. -/
noncomputable def veronesePowElem {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (d : ℕ) :
    veroneseSubalgebra 𝒜 d := ⟨f ^ d, pow_mem_veroneseSubalgebra hf d⟩

/-- Underlying element of `veronesePowElem hf d` in `A` is `f ^ d`. -/
@[simp, grind =]
theorem coe_veronesePowElem {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (d : ℕ) :
    (veronesePowElem hf d : A) = f ^ d := (rfl)

/-- For `f ∈ 𝒜 m`, `veronesePowElem hf d` has Veronese degree `m`. -/
theorem veronesePowElem_mem_veroneseGrading {m : ℕ} {f : A} (hf : f ∈ 𝒜 m) (d : ℕ) :
    veronesePowElem hf d ∈ veroneseGrading 𝒜 d m :=
  mem_veroneseGrading_iff.mpr
    (by simpa [smul_eq_mul, mul_comm] using SetLike.pow_mem_graded d hf)

private lemma pow_mul_eq_pow_mul_pred {M : Type*} [CommMonoid M] (x : M) {d : ℕ} [NeZero d]
    (r : ℕ) : x ^ (d * r) = x ^ r * x ^ ((d - 1) * r) := by
  rw [← pow_add, ← one_add_mul (d - 1) r, add_comm 1 (d - 1), Nat.sub_add_cancel (NeZero.pos d)]

/-- For `[NeZero d]`, `a ∈ 𝒜 (r • m)`, and `f ∈ 𝒜 m`, `a * f ^ ((d - 1) * r)` has degree
`(r * m) * d`. -/
theorem mul_pow_pred_mem_graded {d m r : ℕ} [NeZero d] {a f : A}
    (ha : a ∈ 𝒜 (r • m)) (hf : f ∈ 𝒜 m) :
    a * f ^ ((d - 1) * r) ∈ 𝒜 ((r * m) * d) := by
  have hd1 := Nat.sub_add_cancel (NeZero.pos d)
  convert SetLike.mul_mem_graded ha (SetLike.pow_mem_graded ((d - 1) * r) hf) using 2
  simp only [smul_eq_mul]
  calc (r * m) * d = (1 + (d - 1)) * r * m := by rw [add_comm 1 (d - 1), hd1]; ring
    _ = r * m + (d - 1) * r * m := by ring

private lemma powers_veronesePowElem_le {m d : ℕ} {f : A} (hf : f ∈ 𝒜 m) :
    Submonoid.powers (veronesePowElem hf d : A) ≤
      (Submonoid.powers f).comap (GradedRingHom.id 𝒜) := by
  rintro _ ⟨k, rfl⟩; exact ⟨d * k, by simp [pow_mul]⟩

private noncomputable def powAwayAlgHom {m d : ℕ} {f : A} (hf : f ∈ 𝒜 m) :
    Away 𝒜 (veronesePowElem hf d : A) →ₐ[R] Away 𝒜 f where
  __ := HomogeneousLocalization.map (.id 𝒜) (powers_veronesePowElem_le hf)
  commutes' r := val_injective _ <| by
    rw [HomogeneousLocalization.algebraMap_eq_comp, RingHom.comp_apply,
      show fromZeroRingHom 𝒜 (Submonoid.powers (veronesePowElem hf d : A))
          (algebraMap R (𝒜 0) r) =
        HomogeneousLocalization.mk ⟨0, algebraMap R (𝒜 0) r, 1, one_mem _⟩ from rfl]
    change (HomogeneousLocalization.map (.id 𝒜) (powers_veronesePowElem_le hf)
      (HomogeneousLocalization.mk _)).val = _
    rw [HomogeneousLocalization.map_mk, val_mk, val_algebraMap]
    exact (Localization.mk_one_eq_algebraMap _).trans
      (IsScalarTower.algebraMap_apply R A _ r).symm

/-- For `[NeZero d]` and `f ∈ 𝒜 m`, the localization isomorphism
`ω_{f, d} : Away (veroneseGrading 𝒜 d) (veronesePowElem hf d) ≃ₐ[R] Away 𝒜 f` sending
`b / (f ^ d) ^ k ↦ b / f ^ (d * k)` with inverse
`a / f ^ r ↦ (a * f ^ ((d - 1) * r)) / (f ^ d) ^ r`. -/
noncomputable def veronesePowAwayAlgEquiv {d m : ℕ} [NeZero d] {f : A} (hf : f ∈ 𝒜 m) :
    Away (veroneseGrading 𝒜 d) (veronesePowElem hf d) ≃ₐ[R] Away 𝒜 f :=
  (veroneseAwayAlgEquiv (veronesePowElem_mem_veroneseGrading hf d)).trans
    (AlgEquiv.ofBijective (powAwayAlgHom (d := d) hf) ⟨fun z₁ z₂ hz ↦ by
      obtain ⟨c₁, rfl⟩ := mk_surjective z₁; obtain ⟨c₂, rfl⟩ := mk_surjective z₂
      have hval : (HomogeneousLocalization.map (.id 𝒜) (powers_veronesePowElem_le hf)
          (HomogeneousLocalization.mk c₁)).val =
        (HomogeneousLocalization.map (.id 𝒜) (powers_veronesePowElem_le hf)
          (HomogeneousLocalization.mk c₂)).val := congrArg HomogeneousLocalization.val hz
      rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.map_mk, val_mk, val_mk,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
      obtain ⟨⟨_, N, rfl⟩, hN⟩ := hval
      have hpow : (veronesePowElem hf d : A) ^ N = f ^ ((d - 1) * N) * f ^ N := by
        rw [coe_veronesePowElem, ← pow_mul, pow_mul_eq_pow_mul_pred f N, mul_comm]
      exact val_injective _ <| by
        rw [val_mk, val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨⟨(veronesePowElem hf d : A) ^ N, N, rfl⟩, by
          simp only [GradedRingHom.id_apply] at hN
          calc (veronesePowElem hf d : A) ^ N * (c₂.den * c₁.num)
              = f ^ ((d - 1) * N) * (f ^ N * (c₂.den * c₁.num)) := by rw [hpow, mul_assoc]
            _ = f ^ ((d - 1) * N) * (f ^ N * (c₁.den * c₂.num)) := by rw [hN]
            _ = (veronesePowElem hf d : A) ^ N * (c₁.den * c₂.num) := by rw [← mul_assoc, ← hpow]⟩,
      fun w ↦ by
        obtain ⟨r, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf w
        have hfd := mem_veroneseGrading_iff.mp (veronesePowElem_mem_veroneseGrading hf d)
        have haf : a * f ^ ((d - 1) * r) ∈ 𝒜 (r • (m * d)) := by
          simpa [smul_eq_mul, mul_assoc] using mul_pow_pred_mem_graded (d := d) ha hf
        refine ⟨Away.mk 𝒜 hfd r (a * f ^ ((d - 1) * r)) haf, val_injective _ ?_⟩
        change (HomogeneousLocalization.map (.id 𝒜) (powers_veronesePowElem_le hf)
          (Away.mk 𝒜 hfd r _ haf)).val = _
        rw [Away.mk, HomogeneousLocalization.map_mk, val_mk, Away.val_mk,
          Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, coe_veronesePowElem,
          GradedRingHom.id_apply, ← pow_mul, pow_mul_eq_pow_mul_pred f r]; ring⟩⟩)

/-- Forward action of `veronesePowAwayAlgEquiv hf` on a Veronese fraction `b / (f ^ d) ^ k`. -/
@[simp, grind =]
theorem veronesePowAwayAlgEquiv_mk {d m : ℕ} [NeZero d] {f : A} (hf : f ∈ 𝒜 m)
    (k : ℕ) (b : veroneseSubalgebra 𝒜 d) (hb : b ∈ veroneseGrading 𝒜 d (k • m)) :
    veronesePowAwayAlgEquiv hf
        (Away.mk (veroneseGrading 𝒜 d) (veronesePowElem_mem_veroneseGrading hf d) k b hb) =
      Away.mk 𝒜 hf (d * k) (b : A) (by
        convert mem_veroneseGrading_iff.mp hb using 2; simp only [smul_eq_mul]; ring) := by
  apply val_injective
  change (HomogeneousLocalization.map (.id 𝒜) (powers_veronesePowElem_le hf)
    (veroneseAwayAlgHom d (veronesePowElem hf d)
      (Away.mk (veroneseGrading 𝒜 d) (veronesePowElem_mem_veroneseGrading hf d) k b hb))).val = _
  rw [veroneseAwayAlgHom_mk, Away.mk, HomogeneousLocalization.map_mk, val_mk, Away.val_mk,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [pow_mul]⟩

/-- Inverse action of `veronesePowAwayAlgEquiv hf` on a fraction `a / f ^ r`. -/
@[simp, grind =]
theorem veronesePowAwayAlgEquiv_symm_mk {d m : ℕ} [NeZero d] {f : A} (hf : f ∈ 𝒜 m)
    (r : ℕ) (a : A) (ha : a ∈ 𝒜 (r • m)) :
    (veronesePowAwayAlgEquiv hf).symm (Away.mk 𝒜 hf r a ha) =
      Away.mk (veroneseGrading 𝒜 d) (veronesePowElem_mem_veroneseGrading hf d) r
        ⟨a * f ^ ((d - 1) * r), mem_veroneseSubalgebra_of_mem_mul (mul_pow_pred_mem_graded ha hf)⟩
        (mem_veroneseGrading_iff.mpr
          (by simpa [smul_eq_mul] using mul_pow_pred_mem_graded (d := d) ha hf)) := by
  apply (veronesePowAwayAlgEquiv hf).injective
  rw [AlgEquiv.apply_symm_apply, veronesePowAwayAlgEquiv_mk]
  refine val_injective _ <| by
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, pow_mul_eq_pow_mul_pred f r]; ring⟩

end Localization

end VeroneseAlgebra

end AlgebraicGeometry
