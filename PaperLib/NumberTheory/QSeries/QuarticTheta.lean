module

public import PaperLib.NumberTheory.QSeries.CubicTheta

/-!
# Quartic Ramanujan $\varphi$-Identity via Lipschitz Quaternions

Building on the $3$-dissection of Ramanujan's $\varphi(X)$ and the auxiliary theta series
`PowerSeries.xThetaSeries` from `PaperLib.NumberTheory.QSeries.CubicTheta`, this module proves
the quartic identity
$$\varphi(X)^4 = \varphi(X^3)^4 + 8 X \varphi(X^3) X(X)^3$$
in `R⟦X⟧` over an arbitrary commutative ring `R`, using an explicit norm-tripling Lipschitz
quaternion bijection on $\mathbb{Z}^4$ (`PowerSeries.ramanujanPhi_pow_four_eq`), together with
the low-degree four-square evaluation `PowerSeries.coeff_ramanujanPhi_pow_four_low`.

## Main declarations

* `PowerSeries.ramanujanPhi_pow_four_eq`: characteristic-free quartic identity
  $\varphi(X)^4 = \varphi(X^3)^4 + 8 X \varphi(X^3) X(X)^3$ in `R⟦X⟧`.
* `PowerSeries.coeff_ramanujanPhi_pow_four_low`: `[X^1] φ(X)^4 = 8` and `[X^3] φ(X)^4 = 32`
  over `ℤ`.

## References

* James A. Sellers, Roberto Tauraso, *Arithmetic properties of MacMahon-type sums of divisors*,
  arXiv:2411.11404 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

open scoped PowerSeries.WithPiTopology

section QuarticPhiHelpers

private lemma natCast_xExp (k : ℤ) : ((3 * k ^ 2 + 2 * k).natAbs : ℤ) = 3 * k ^ 2 + 2 * k :=
  Int.ofNat_natAbs_of_nonneg (by rcases le_or_gt 0 k with hk | hk <;> nlinarith)

private lemma natAbs_sq_cast (x : ℤ) : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
  rw [Nat.cast_pow, Int.natAbs_sq]

private lemma coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R] {f g : R⟦X⟧} {n : ℕ}
    (h : X ^ (n + 1) ∣ f - g) : coeff n f = coeff n g := by
  have h0 := X_pow_dvd_iff.mp h n (Nat.lt_succ_self n); rwa [map_sub, sub_eq_zero] at h0

private lemma map_expand_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {p : ℕ} (hp : p ≠ 0) (f : R⟦X⟧) : map φ (expand p hp f) = expand p hp (map φ f) := by
  ext n; rw [coeff_map]
  by_cases h : p ∣ n
  · obtain ⟨k, rfl⟩ := h; rw [coeff_expand_mul, coeff_expand_mul, coeff_map]
  · rw [coeff_expand_of_not_dvd p hp f h, map_zero, coeff_expand_of_not_dvd p hp (map φ f) h]

private lemma map_ramanujanPhi {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map φ (ramanujanPhi R) = ramanujanPhi S := by
  ext n; rw [coeff_map, coeff_ramanujanPhi, coeff_ramanujanPhi]
  split_ifs with h1 h2
  · exact map_one φ
  · exact map_ofNat φ 2
  · exact map_zero φ

end QuarticPhiHelpers

section LipschitzQuaternions

private abbrev Int4 := (ℤ × ℤ) × (ℤ × ℤ)

private def quatSublattice (t : Int4) : Prop :=
  3 ∣ t.1.1 + t.1.2 + t.2.1 ∧ 3 ∣ t.1.1 - t.2.1 + t.2.2

private def quatLatticeEquiv : Int4 ≃ {t : Int4 // quatSublattice t} where
  toFun p :=
    ⟨((p.1.1 - p.1.2 - p.2.1, p.1.1 + p.1.2 - p.2.2),
      (p.1.1 + p.2.1 + p.2.2, p.1.2 - p.2.1 + p.2.2)),
     ⟨⟨p.1.1, by ring⟩, ⟨-p.2.1, by ring⟩⟩⟩
  invFun t :=
    (((t.val.1.1 + t.val.1.2 + t.val.2.1) / 3, (-t.val.1.1 + t.val.1.2 + t.val.2.2) / 3),
     ((-t.val.1.1 + t.val.2.1 - t.val.2.2) / 3, (-t.val.1.2 + t.val.2.1 + t.val.2.2) / 3))
  left_inv p := by rcases p with ⟨⟨w, x⟩, ⟨y, z⟩⟩; ext <;> dsimp only <;> omega
  right_inv t := by
    rcases t with ⟨⟨⟨A, B⟩, ⟨C, D⟩⟩, ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩⟩
    dsimp only at hm₁ hm₂
    refine Subtype.ext ?_
    ext <;> dsimp only <;> omega

private def quatModThreeToClass (t : {t : Int4 // quatSublattice t}) :
    Int4 ⊕ (Fin 8 × Int4) :=
  let A := t.val.1.1; let B := t.val.1.2; let C := t.val.2.1; let D := t.val.2.2
  if A % 3 = 0 then
    if C % 3 = 0 then Sum.inl ((A / 3, B / 3), (C / 3, D / 3))
    else if C % 3 = 1 then Sum.inr (2, ((A / 3, (-B - 1) / 3), ((C - 1) / 3, (D - 1) / 3)))
    else Sum.inr (3, ((A / 3, (B - 1) / 3), ((-C - 1) / 3, (-D - 1) / 3)))
  else if A % 3 = 1 then
    if C % 3 = 0 then Sum.inr (0, ((C / 3, (A - 1) / 3), ((-B - 1) / 3, (-D - 1) / 3)))
    else if C % 3 = 1 then Sum.inr (4, ((D / 3, (A - 1) / 3), ((B - 1) / 3, (C - 1) / 3)))
    else Sum.inr (6, ((B / 3, (A - 1) / 3), ((-C - 1) / 3, (D - 1) / 3)))
  else
    if C % 3 = 0 then Sum.inr (1, ((C / 3, (-A - 1) / 3), ((B - 1) / 3, (D - 1) / 3)))
    else if C % 3 = 1 then Sum.inr (7, ((B / 3, (-A - 1) / 3), ((C - 1) / 3, (-D - 1) / 3)))
    else Sum.inr (5, ((D / 3, (-A - 1) / 3), ((-B - 1) / 3, (-C - 1) / 3)))

private def quatClassToModThree : Int4 ⊕ (Fin 8 × Int4) → {t : Int4 // quatSublattice t}
  | Sum.inl ((k₀, k₁), (k₂, k₃)) =>
      ⟨((3 * k₀, 3 * k₁), (3 * k₂, 3 * k₃)), ⟨⟨k₀ + k₁ + k₂, by ring⟩, ⟨k₀ - k₂ + k₃, by ring⟩⟩⟩
  | Sum.inr (r, ((k₀, k₁), (k₂, k₃))) =>
      match r with
      | ⟨0, _⟩ => ⟨((3 * k₁ + 1, -(3 * k₂ + 1)), (3 * k₀, -(3 * k₃ + 1))),
          ⟨⟨k₁ - k₂ + k₀, by ring⟩, ⟨k₁ - k₀ - k₃, by ring⟩⟩⟩
      | ⟨1, _⟩ => ⟨((-(3 * k₁ + 1), 3 * k₂ + 1), (3 * k₀, 3 * k₃ + 1)),
          ⟨⟨-k₁ + k₂ + k₀, by ring⟩, ⟨-k₁ - k₀ + k₃, by ring⟩⟩⟩
      | ⟨2, _⟩ => ⟨((3 * k₀, -(3 * k₁ + 1)), (3 * k₂ + 1, 3 * k₃ + 1)),
          ⟨⟨k₀ - k₁ + k₂, by ring⟩, ⟨k₀ - k₂ + k₃, by ring⟩⟩⟩
      | ⟨3, _⟩ => ⟨((3 * k₀, 3 * k₁ + 1), (-(3 * k₂ + 1), -(3 * k₃ + 1))),
          ⟨⟨k₀ + k₁ - k₂, by ring⟩, ⟨k₀ + k₂ - k₃, by ring⟩⟩⟩
      | ⟨4, _⟩ => ⟨((3 * k₁ + 1, 3 * k₂ + 1), (3 * k₃ + 1, 3 * k₀)),
          ⟨⟨k₁ + k₂ + k₃ + 1, by ring⟩, ⟨k₁ - k₃ + k₀, by ring⟩⟩⟩
      | ⟨5, _⟩ => ⟨((-(3 * k₁ + 1), -(3 * k₂ + 1)), (-(3 * k₃ + 1), 3 * k₀)),
          ⟨⟨-k₁ - k₂ - k₃ - 1, by ring⟩, ⟨-k₁ + k₃ + k₀, by ring⟩⟩⟩
      | ⟨6, _⟩ => ⟨((3 * k₁ + 1, 3 * k₀), (-(3 * k₂ + 1), 3 * k₃ + 1)),
          ⟨⟨k₁ + k₀ - k₂, by ring⟩, ⟨k₁ + k₂ + k₃ + 1, by ring⟩⟩⟩
      | ⟨7, _⟩ => ⟨((-(3 * k₁ + 1), 3 * k₀), (3 * k₂ + 1, -(3 * k₃ + 1))),
          ⟨⟨-k₁ + k₀ + k₂, by ring⟩, ⟨-k₁ - k₂ - k₃ - 1, by ring⟩⟩⟩

private def quatResidueEquiv : {t : Int4 // quatSublattice t} ≃ Int4 ⊕ (Fin 8 × Int4) where
  toFun := quatModThreeToClass
  invFun := quatClassToModThree
  left_inv t := by
    rcases t with ⟨⟨⟨A, B⟩, ⟨C, D⟩⟩, ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩⟩
    dsimp only at hm₁ hm₂
    dsimp only [quatModThreeToClass]
    split_ifs <;> refine Subtype.ext ?_ <;> (ext <;> dsimp only [quatClassToModThree] <;> omega)
  right_inv x := by
    rcases x with ⟨⟨k₀, k₁⟩, ⟨k₂, k₃⟩⟩ | ⟨r, ⟨⟨k₀, k₁⟩, ⟨k₂, k₃⟩⟩⟩
    · dsimp only [quatClassToModThree, quatModThreeToClass]
      have h0 : ∀ m : ℤ, (3 * m) % 3 = 0 := fun m ↦ by omega
      have hd : ∀ m : ℤ, (3 * m) / 3 = m := fun m ↦ by omega
      simp only [h0, ↓reduceIte, hd]
    · fin_cases r <;> dsimp only [quatClassToModThree, quatModThreeToClass] <;>
        (split_ifs <;> first | omega | (congr 1; ext <;> dsimp only <;> omega))

private def quatSplitEquiv : Int4 ≃ Int4 ⊕ (Fin 8 × Int4) :=
  quatLatticeEquiv.trans quatResidueEquiv

private def norm4 (p : Int4) : ℕ :=
  p.1.1.natAbs ^ 2 + p.1.2.natAbs ^ 2 + p.2.1.natAbs ^ 2 + p.2.2.natAbs ^ 2

private def xNorm4 (p : Int4) : ℕ :=
  1 + 3 * p.1.1.natAbs ^ 2 + (3 * p.1.2 ^ 2 + 2 * p.1.2).natAbs +
    (3 * p.2.1 ^ 2 + 2 * p.2.1).natAbs + (3 * p.2.2 ^ 2 + 2 * p.2.2).natAbs

private lemma three_mul_norm4_symm (t : {t : Int4 // quatSublattice t}) :
    3 * norm4 (quatLatticeEquiv.symm t) = norm4 t.val := by
  rcases t with ⟨⟨⟨A, B⟩, ⟨C, D⟩⟩, ⟨h1, h2⟩⟩
  set p := quatLatticeEquiv.symm ⟨((A, B), (C, D)), ⟨h1, h2⟩⟩
  have hp : quatLatticeEquiv p = ⟨((A, B), (C, D)), ⟨h1, h2⟩⟩ :=
    quatLatticeEquiv.apply_symm_apply _
  have hA : p.1.1 - p.1.2 - p.2.1 = A := congrArg (·.val.1.1) hp
  have hB : p.1.1 + p.1.2 - p.2.2 = B := congrArg (·.val.1.2) hp
  have hC : p.1.1 + p.2.1 + p.2.2 = C := congrArg (·.val.2.1) hp
  have hD : p.1.2 - p.2.1 + p.2.2 = D := congrArg (·.val.2.2) hp
  have hZ : ((3 * norm4 p : ℕ) : ℤ) = (norm4 ((A, B), (C, D)) : ℤ) := by
    dsimp only [norm4]; rw [Nat.cast_mul, Nat.cast_ofNat]
    simp only [Nat.cast_add, natAbs_sq_cast, ← hA, ← hB, ← hC, ← hD]; ring
  exact_mod_cast hZ

private lemma norm4_quatSplitEquiv_symm_inl (q : Int4) :
    norm4 (quatSplitEquiv.symm (Sum.inl q)) = 3 * norm4 q := by
  have h := three_mul_norm4_symm (quatResidueEquiv.symm (Sum.inl q))
  change 3 * norm4 (quatSplitEquiv.symm (Sum.inl q)) =
    norm4 (quatClassToModThree (Sum.inl q)).val at h
  rcases q with ⟨⟨k₀, k₁⟩, ⟨k₂, k₃⟩⟩
  have hZ : (norm4 ((3 * k₀, 3 * k₁), (3 * k₂, 3 * k₃)) : ℤ) =
      ((9 * norm4 ((k₀, k₁), (k₂, k₃)) : ℕ) : ℤ) := by
    dsimp only [norm4]; simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, natAbs_sq_cast]; ring
  have h9 : norm4 ((3 * k₀, 3 * k₁), (3 * k₂, 3 * k₃)) = 9 * norm4 ((k₀, k₁), (k₂, k₃)) := by
    exact_mod_cast hZ
  dsimp only [quatClassToModThree] at h; omega

private lemma norm4_quatSplitEquiv_symm_inr (r : Fin 8) (q : Int4) :
    norm4 (quatSplitEquiv.symm (Sum.inr (r, q))) = xNorm4 q := by
  have h := three_mul_norm4_symm (quatResidueEquiv.symm (Sum.inr (r, q)))
  change 3 * norm4 (quatSplitEquiv.symm (Sum.inr (r, q))) =
    norm4 (quatClassToModThree (Sum.inr (r, q))).val at h
  rcases q with ⟨⟨k₀, k₁⟩, ⟨k₂, k₃⟩⟩
  have hZ : (norm4 (quatClassToModThree (Sum.inr (r, ((k₀, k₁), (k₂, k₃))))).val : ℤ) =
      ((3 * xNorm4 ((k₀, k₁), (k₂, k₃)) : ℕ) : ℤ) := by
    dsimp only [xNorm4]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add,
      Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, natAbs_sq_cast, natCast_xExp, natCast_xExp,
      natCast_xExp]
    fin_cases r <;>
      (dsimp only [quatClassToModThree, norm4]; simp only [Nat.cast_add, natAbs_sq_cast]; ring)
  have h3 : norm4 (quatClassToModThree (Sum.inr (r, ((k₀, k₁), (k₂, k₃))))).val =
      3 * xNorm4 ((k₀, k₁), (k₂, k₃)) := by exact_mod_cast hZ
  omega

private lemma coeff_tsum_quad_eq_sum_box
    {f₁ f₂ f₃ f₄ : ℤ → ℤ⟦X⟧}
    (h1 : ∀ (d : ℕ) (k : ℤ), k ∉ Finset.Icc (-(d : ℤ)) d → (X : ℤ⟦X⟧) ^ (d + 1) ∣ f₁ k)
    (h2 : ∀ (d : ℕ) (k : ℤ), k ∉ Finset.Icc (-(d : ℤ)) d → (X : ℤ⟦X⟧) ^ (d + 1) ∣ f₂ k)
    (h3 : ∀ (d : ℕ) (k : ℤ), k ∉ Finset.Icc (-(d : ℤ)) d → (X : ℤ⟦X⟧) ^ (d + 1) ∣ f₃ k)
    (h4 : ∀ (d : ℕ) (k : ℤ), k ∉ Finset.Icc (-(d : ℤ)) d → (X : ℤ⟦X⟧) ^ (d + 1) ∣ f₄ k)
    (d : ℕ) :
    let : TopologicalSpace ℤ := ⊥
    coeff d ((∑' a, f₁ a) * (∑' b, f₂ b) * (∑' c, f₃ c) * (∑' e, f₄ e)) =
      ∑ᶠ p : Int4, coeff d (f₁ p.1.1 * f₂ p.1.2 * f₃ p.2.1 * f₄ p.2.2) := by
  let : TopologicalSpace ℤ := ⊥; have : DiscreteTopology ℤ := ⟨rfl⟩
  change coeff d ((∑' a, f₁ a) * (∑' b, f₂ b) * (∑' c, f₃ c) * (∑' e, f₄ e)) = _
  set s : ℕ → Finset ℤ := fun n ↦ Finset.Icc (-(n : ℤ)) n
  have hdvd1 : ∀ {u : ℤ → ℤ⟦X⟧}, (∀ n k, k ∉ s n → (X : ℤ⟦X⟧) ^ (n + 1) ∣ u k) →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ (∑' k, u k) - ∑ k ∈ s d, u k := fun {u} hu ↦ by
    have hsu : HasSum u (mk fun n ↦ coeff n (∑ i ∈ s n, u i)) := by
      rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro n; rw [coeff_mk, map_sum]
      exact hasSum_sum_of_ne_finset_zero fun i hi ↦
        X_pow_dvd_iff.mp (hu n i hi) n (Nat.lt_succ_self n)
    rw [X_pow_dvd_iff]; intro k hk
    rw [map_sub, hsu.tsum_eq, coeff_mk, map_sum, map_sum, sub_eq_zero]
    have h0k : ∀ i, i ∉ s k ∩ s d → coeff k (u i) = 0 := fun i hi ↦ by
      rcases not_and_or.mp (Finset.mem_inter.not.mp hi) with ha | hb
      · exact X_pow_dvd_iff.mp (hu k i ha) k (Nat.lt_succ_self k)
      · exact X_pow_dvd_iff.mp (hu d i hb) k hk
    rw [← Finset.sum_subset Finset.inter_subset_left (fun i _ hi ↦ h0k i hi),
      ← Finset.sum_subset Finset.inter_subset_right (fun i _ hi ↦ h0k i hi)]
  have hmul_dvd : ∀ {A₁ B₁ A₂ B₂ : ℤ⟦X⟧}, (X : ℤ⟦X⟧) ^ (d + 1) ∣ A₁ - B₁ →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ A₂ - B₂ → (X : ℤ⟦X⟧) ^ (d + 1) ∣ A₁ * A₂ - B₁ * B₂ :=
    fun {A₁ B₁ A₂ B₂} ha hb ↦ by
      rw [show A₁ * A₂ - B₁ * B₂ = (A₁ - B₁) * A₂ + B₁ * (A₂ - B₂) by ring]
      exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)
  have hd4 := hmul_dvd (hmul_dvd (hmul_dvd (hdvd1 h1) (hdvd1 h2)) (hdvd1 h3)) (hdvd1 h4)
  rw [coeff_eq_of_X_pow_dvd_sub hd4]
  set Box4 : Finset Int4 := (s d ×ˢ s d) ×ˢ (s d ×ˢ s d)
  have hprod_sum : (∑ a ∈ s d, f₁ a) * (∑ b ∈ s d, f₂ b) *
      (∑ c ∈ s d, f₃ c) * (∑ e ∈ s d, f₄ e) =
      ∑ p ∈ Box4, (f₁ p.1.1 * f₂ p.1.2 * f₃ p.2.1 * f₄ p.2.2) := by
    rw [mul_assoc (_ * _), Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul_sum,
      ← Finset.sum_product', Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hprod_sum, map_sum]; symm
  refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
  rw [Finset.mem_coe]; dsimp only [Box4]
  rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
  by_contra hnot; apply hp
  rcases not_and_or.mp hnot with h12 | h34
  · rcases not_and_or.mp h12 with ha | hb
    · exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (h1 d p.1.1 ha) _) _) _) d (Nat.lt_succ_self d)
    · exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (h2 d p.1.2 hb) _) _) _) d (Nat.lt_succ_self d)
  · rcases not_and_or.mp h34 with hc | he
    · exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (h3 d p.2.1 hc) _) _) d (Nat.lt_succ_self d)
    · exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (h4 d p.2.2 he) _) d (Nat.lt_succ_self d)

private lemma finsum_sum_split {α β M : Type*} [AddCommMonoid M] {h : α ⊕ β → M}
    (hf : (Function.support (fun a ↦ h (Sum.inl a))).Finite)
    (hg : (Function.support (fun b ↦ h (Sum.inr b))).Finite) :
    (∑ᶠ x : α ⊕ β, h x) = (∑ᶠ a : α, h (Sum.inl a)) + (∑ᶠ b : β, h (Sum.inr b)) := by
  classical
  set sa := hf.toFinset; set sb := hg.toFinset
  have hsa : Function.support (fun a ↦ h (Sum.inl a)) ⊆ ↑sa := fun a ha ↦ by simp [sa, ha]
  have hsb : Function.support (fun b ↦ h (Sum.inr b)) ⊆ ↑sb := fun b hb ↦ by simp [sb, hb]
  rw [finsum_eq_sum_of_support_subset _ hsa, finsum_eq_sum_of_support_subset _ hsb]
  refine (finsum_eq_sum_of_support_subset h (s := sa.disjSum sb) fun x hx ↦ ?_).trans
    (Finset.sum_disjSum sa sb h)
  rw [Finset.mem_coe, Finset.mem_disjSum]
  rcases x with a | b <;> [exact Or.inl ⟨a, hsa hx, rfl⟩; exact Or.inr ⟨b, hsb hx, rfl⟩]

private lemma finsum_fin_eight_prod {α M : Type*} [AddCommMonoid M] {g : α → M}
    (hg : (Function.support g).Finite) :
    (∑ᶠ p : Fin 8 × α, g p.2) = (8 : ℕ) • ∑ᶠ a : α, g a := by
  classical
  set sa := hg.toFinset
  have hsa : Function.support g ⊆ ↑sa := fun a ha ↦ by simp [sa, ha]
  have hprod : Function.support (fun p : Fin 8 × α ↦ g p.2) ⊆
      (Finset.univ ×ˢ sa : Finset (Fin 8 × α)) := by
    intro p hp; rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe]
    exact ⟨Finset.mem_univ p.1, hsa hp⟩
  rw [finsum_eq_sum_of_support_subset _ hsa, finsum_eq_sum_of_support_subset _ hprod,
    Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma ramanujanPhi_pow_four_int :
    ramanujanPhi ℤ ^ 4 = expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4 +
      (8 : ℕ) • (X * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) * xThetaSeries ℤ ^ 3) := by
  let : TopologicalSpace ℤ := ⊥; have : DiscreteTopology ℤ := ⟨rfl⟩
  have hphi3 : expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) =
      ∑' k : ℤ, (X : ℤ⟦X⟧) ^ (3 * k.natAbs ^ 2) := by
    rw [ramanujanPhi_eq_tsum, expand_tsum hasSum_ramanujanPhi.summable]
    exact tsum_congr fun k ↦ by rw [map_pow, expand_X, ← pow_mul]
  have hd_sq : ∀ (d : ℕ) (k : ℤ), k ∉ Finset.Icc (-(d : ℤ)) d →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ (X : ℤ⟦X⟧) ^ k.natAbs ^ 2 := fun d k hk ↦ by
    rw [Finset.mem_Icc] at hk; have : d < k.natAbs := by omega
    exact pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)
  have hd_3sq : ∀ (d : ℕ) (k : ℤ), k ∉ Finset.Icc (-(d : ℤ)) d →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ (X : ℤ⟦X⟧) ^ (3 * k.natAbs ^ 2) := fun d k hk ↦ by
    rw [Finset.mem_Icc] at hk; have : d < k.natAbs := by omega
    exact pow_dvd_pow (X : ℤ⟦X⟧) (by nlinarith)
  have hd_X3sq : ∀ (d : ℕ) (k : ℤ), k ∉ Finset.Icc (-(d : ℤ)) d →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ X * (X : ℤ⟦X⟧) ^ (3 * k.natAbs ^ 2) := fun d k hk ↦
    dvd_mul_of_dvd_right (hd_3sq d k hk) _
  have hd_x : ∀ (d : ℕ) (k : ℤ), k ∉ Finset.Icc (-(d : ℤ)) d →
      (X : ℤ⟦X⟧) ^ (d + 1) ∣ (X : ℤ⟦X⟧) ^ (3 * k ^ 2 + 2 * k).natAbs := fun d k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have hle : k.natAbs ≤ (3 * k ^ 2 + 2 * k).natAbs := by
      have hZ := natCast_xExp k
      rcases le_or_gt 0 k with h0 | h0
      · have habs : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg h0
        have : k ≤ 3 * k ^ 2 + 2 * k := by nlinarith
        omega
      · have habs : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos h0.le
        have : -k ≤ 3 * k ^ 2 + 2 * k := by nlinarith
        omega
    exact pow_dvd_pow (X : ℤ⟦X⟧) (by omega)
  ext d; rw [map_add, map_nsmul]
  have hLHS : coeff d (ramanujanPhi ℤ ^ 4) =
      ∑ᶠ p : Int4, coeff d ((X : ℤ⟦X⟧) ^ norm4 p) := by
    rw [show ramanujanPhi ℤ ^ 4 =
        ramanujanPhi ℤ * ramanujanPhi ℤ * ramanujanPhi ℤ * ramanujanPhi ℤ by ring,
      ramanujanPhi_eq_tsum, coeff_tsum_quad_eq_sum_box hd_sq hd_sq hd_sq hd_sq d]
    exact finsum_congr fun p ↦ by simp only [norm4, pow_add]
  have hR0 : coeff d (expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4) =
      ∑ᶠ q : Int4, coeff d ((X : ℤ⟦X⟧) ^ (3 * norm4 q)) := by
    rw [show expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4 =
        expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) *
          expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) by ring,
      hphi3, coeff_tsum_quad_eq_sum_box hd_3sq hd_3sq hd_3sq hd_3sq d]
    exact finsum_congr fun q ↦ by simp only [norm4, mul_add, pow_add]
  have hXphi3 : X * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) =
      ∑' k : ℤ, (X : ℤ⟦X⟧) * X ^ (3 * k.natAbs ^ 2) := by
    rw [hphi3]
    have hcont : Continuous (fun s : ℤ⟦X⟧ ↦ (X : ℤ⟦X⟧) * s) :=
      continuous_const.mul continuous_id
    have hs : Summable fun k : ℤ ↦ (X : ℤ⟦X⟧) ^ (3 * k.natAbs ^ 2) := by
      simpa [map_pow, expand_X, ← pow_mul] using
        (hasSum_expand (hasSum_ramanujanPhi (R := ℤ)) 3 (NeZero.ne 3)).summable
    exact (hs.hasSum.map (AddMonoidHom.mk ⟨fun s ↦ X * s, mul_zero _⟩ (mul_add _))
      hcont).tsum_eq.symm
  have hR1 : coeff d (X * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) * xThetaSeries ℤ ^ 3) =
      ∑ᶠ q : Int4, coeff d ((X : ℤ⟦X⟧) ^ xNorm4 q) := by
    rw [show X * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) * xThetaSeries ℤ ^ 3 =
        (X * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ)) * xThetaSeries ℤ *
          xThetaSeries ℤ * xThetaSeries ℤ by ring,
      hXphi3, xThetaSeries_eq_tsum, coeff_tsum_quad_eq_sum_box hd_X3sq hd_x hd_x hd_x d]
    exact finsum_congr fun q ↦ by simp only [xNorm4, pow_add, pow_one]
  rw [hLHS, hR0, hR1, ← finsum_comp_equiv quatSplitEquiv.symm]
  set s := Finset.Icc (-(d : ℤ)) d
  set Box4 : Finset Int4 := (s ×ˢ s) ×ˢ (s ×ˢ s)
  have hsupp_norm : (Function.support fun p : Int4 ↦ coeff d ((X : ℤ⟦X⟧) ^ norm4 p)).Finite := by
    refine Box4.finite_toSet.subset fun p hp ↦ ?_
    rw [Finset.mem_coe]; dsimp only [Box4, s]
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product,
      Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
    by_contra hnot; apply hp
    have hdgt : d < norm4 p := by
      dsimp only [norm4]
      rcases not_and_or.mp hnot with h12 | h34
      · rcases not_and_or.mp h12 with ha | hb
        · have : d < p.1.1.natAbs := by omega
          nlinarith
        · have : d < p.1.2.natAbs := by omega
          nlinarith
      · rcases not_and_or.mp h34 with hc | he
        · have : d < p.2.1.natAbs := by omega
          nlinarith
        · have : d < p.2.2.natAbs := by omega
          nlinarith
    change coeff d ((X : ℤ⟦X⟧) ^ norm4 p) = 0
    rw [coeff_X_pow, ite_eq_right (by omega)]
  have hcomp_supp : (Function.support fun x : Int4 ⊕ (Fin 8 × Int4) ↦
      coeff d ((X : ℤ⟦X⟧) ^ norm4 (quatSplitEquiv.symm x))).Finite :=
    hsupp_norm.preimage quatSplitEquiv.symm.injective.injOn
  have hL_supp : (Function.support fun q : Int4 ↦
      coeff d ((X : ℤ⟦X⟧) ^ norm4 (quatSplitEquiv.symm (Sum.inl q)))).Finite :=
    hcomp_supp.preimage Sum.inl_injective.injOn
  have hR_supp : (Function.support fun rq : Fin 8 × Int4 ↦
      coeff d ((X : ℤ⟦X⟧) ^ norm4 (quatSplitEquiv.symm (Sum.inr rq)))).Finite :=
    hcomp_supp.preimage Sum.inr_injective.injOn
  rw [finsum_sum_split hL_supp hR_supp]
  congr 1
  · exact finsum_congr fun q ↦ by rw [norm4_quatSplitEquiv_symm_inl]
  · have hcongr : (∑ᶠ rq : Fin 8 × Int4,
        coeff d ((X : ℤ⟦X⟧) ^ norm4 (quatSplitEquiv.symm (Sum.inr rq)))) =
        ∑ᶠ rq : Fin 8 × Int4, coeff d ((X : ℤ⟦X⟧) ^ xNorm4 rq.2) :=
      finsum_congr fun ⟨r, q⟩ ↦ by rw [norm4_quatSplitEquiv_symm_inr]
    have hx_supp : (Function.support fun q : Int4 ↦ coeff d ((X : ℤ⟦X⟧) ^ xNorm4 q)).Finite := by
      have hinj : Function.Injective fun q : Int4 ↦ ((0 : Fin 8), q) := fun a b hab ↦ by
        cases hab; rfl
      have h0 : (Function.support fun q : Int4 ↦
          coeff d ((X : ℤ⟦X⟧) ^ norm4 (quatSplitEquiv.symm (Sum.inr (0, q))))).Finite :=
        hR_supp.preimage hinj.injOn
      simpa only [norm4_quatSplitEquiv_symm_inr] using h0
    rw [hcongr, finsum_fin_eight_prod hx_supp]

/-- **Quartic $\varphi(X)^4$ identity**: over any commutative ring `R`,
$\varphi(X)^4 = \varphi(X^3)^4 + 8 X \varphi(X^3) X(X)^3$ in `R⟦X⟧`. -/
theorem ramanujanPhi_pow_four_eq (R : Type*) [CommRing R] :
    ramanujanPhi R ^ 4 =
      expand 3 (NeZero.ne 3) (ramanujanPhi R) ^ 4 +
        (8 : ℕ) • (X * expand 3 (NeZero.ne 3) (ramanujanPhi R) * xThetaSeries R ^ 3) := by
  have h := congrArg (map (Int.castRingHom R)) ramanujanPhi_pow_four_int
  rwa [map_pow, map_ramanujanPhi, map_add, map_pow, map_expand_eq, map_ramanujanPhi, map_nsmul,
    map_mul, map_mul, map_X, map_expand_eq, map_ramanujanPhi, map_pow, map_xThetaSeries] at h

/-- Low-degree Jacobi four-square representation counts: `[X^1] φ(X)^4 = 8` and
`[X^3] φ(X)^4 = 32` over `ℤ`, matching `0 + 8 * 1 = 8` and `8 + 8 * 3 = 32` via
`ramanujanPhi_pow_four_eq`. -/
theorem coeff_ramanujanPhi_pow_four_low :
    coeff 1 (ramanujanPhi ℤ ^ 4) = 8 ∧ coeff 3 (ramanujanPhi ℤ ^ 4) = 32 := by
  rw [ramanujanPhi_pow_four_eq ℤ]; constructor
  · rw [map_add, map_nsmul]
    have h0 : coeff 1 (expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4) = 0 := by
      rw [show expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4 =
        expand 3 (NeZero.ne 3) (ramanujanPhi ℤ ^ 4) by rw [← map_pow]]
      exact coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by decide)
    have h1 : coeff 1 (X * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) * xThetaSeries ℤ ^ 3) = 1 := by
      rw [mul_assoc, ← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff, map_mul, map_pow, constantCoeff_expand,
        constantCoeff_ramanujanPhi, constantCoeff_xThetaSeries]; norm_num
    rw [h0, h1]; norm_num
  · rw [map_add, map_nsmul]
    have h0 : coeff 3 (expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4) = 8 := by
      rw [show expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) ^ 4 =
        expand 3 (NeZero.ne 3) (ramanujanPhi ℤ ^ 4) by rw [← map_pow]]
      have h31 : coeff 3 (expand 3 (NeZero.ne 3) (ramanujanPhi ℤ ^ 4)) =
          coeff 1 (ramanujanPhi ℤ ^ 4) := coeff_expand_mul 3 (NeZero.ne 3) (ramanujanPhi ℤ ^ 4) 1
      rw [h31]
      rw [show ramanujanPhi ℤ ^ 4 = (ramanujanPhi ℤ ^ 2) ^ 2 by ring, sq, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_one]
      have hc0 : coeff 0 (ramanujanPhi ℤ ^ 2) = 1 := by
        rw [coeff_zero_eq_constantCoeff, map_pow, constantCoeff_ramanujanPhi, one_pow]
      have hc1 : coeff 1 (ramanujanPhi ℤ ^ 2) = 4 := by
        have hphi1 : coeff 1 (ramanujanPhi ℤ) = 2 := coeff_ramanujanPhi_sq ℤ one_ne_zero
        rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_one]
        simp only [Nat.sub_zero, Nat.sub_self, coeff_ramanujanPhi_zero, hphi1]; norm_num
      rw [hc0, hc1]; norm_num
    have hx3_2 : coeff 2 (expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) * xThetaSeries ℤ ^ 3) = 3 := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one,
        show (0 : ℕ) = 3 * 0 from rfl, coeff_expand_mul, coeff_ramanujanPhi_zero,
        coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by decide : ¬ 3 ∣ 1),
        coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ (by decide : ¬ 3 ∣ 2)]
      have hx2 : coeff 2 (xThetaSeries ℤ ^ 3) = 3 := by
        rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have hl := xThetaSeries_low_coeffs ℤ
        have hxs0 : coeff 0 (xThetaSeries ℤ ^ 2) = 1 := by
          rw [coeff_zero_eq_constantCoeff, map_pow, constantCoeff_xThetaSeries, one_pow]
        have hxs1 : coeff 1 (xThetaSeries ℤ ^ 2) = 2 := by
          rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Finset.sum_range_succ, Finset.sum_range_one]
          simp only [Nat.sub_zero, Nat.sub_self, hl.1, hl.2.1]; norm_num
        have hxs2 : coeff 2 (xThetaSeries ℤ ^ 2) = 1 := by
          rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [Nat.sub_zero, show 2 - 1 = 1 from rfl, Nat.sub_self, hl.1, hl.2.1, hl.2.2.1]
          norm_num
        simp only [Nat.sub_zero, show 2 - 1 = 1 from rfl, Nat.sub_self, hxs0, hxs1, hxs2,
          hl.1, hl.2.1, hl.2.2.1]; norm_num
      rw [hx2]; norm_num
    have h1 : coeff 3 (X * expand 3 (NeZero.ne 3) (ramanujanPhi ℤ) * xThetaSeries ℤ ^ 3) = 3 := by
      rw [mul_assoc, ← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul', ite_eq_left (by decide : 1 ≤ 3),
        show 3 - 1 = 2 from rfl, hx3_2]
    rw [h0, h1]; norm_num

end LipschitzQuaternions

end PowerSeries
