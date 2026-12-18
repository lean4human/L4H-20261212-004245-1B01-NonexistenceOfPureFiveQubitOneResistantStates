import Mathlib
import Target

open scoped BigOperators CStarAlgebra ComplexOrder MatrixOrder

private def c5ZSign (b : Bool) : ℂ :=
  if b then -1 else 1

private def c5EdgeBit (a b : Bool) : ℂ :=
  if a && b then -1 else 1

private def c5Sign (x : Fin 5 → Bool) : ℂ :=
  c5EdgeBit (x 0) (x 1) * c5EdgeBit (x 1) (x 2) * c5EdgeBit (x 2) (x 3) *
    c5EdgeBit (x 3) (x 4) * c5EdgeBit (x 4) (x 0)

private noncomputable def c5InvSqrt32 : ℂ :=
  ((Real.sqrt 32 : ℝ) : ℂ)⁻¹

private noncomputable def c5InvSqrt2 : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private noncomputable def c5Psi (x : Fin 5 → Bool) : ℂ :=
  c5InvSqrt32 * c5Sign x

private noncomputable def c5Rho : Matrix (Fin 5 → Bool) (Fin 5 → Bool) ℂ :=
  Matrix.vecMulVec c5Psi (star c5Psi)

private lemma c5ZSign_sq (b : Bool) : c5ZSign b * c5ZSign b = 1 := by
  cases b <;> simp [c5ZSign]

private lemma c5EdgeBit_sq (a b : Bool) : c5EdgeBit a b * c5EdgeBit a b = 1 := by
  cases a <;> cases b <;> simp [c5EdgeBit]

private lemma c5EdgeBit_star (a b : Bool) : star (c5EdgeBit a b) = c5EdgeBit a b := by
  cases a <;> cases b <;> simp [c5EdgeBit]

private lemma c5EdgeBit_mul_not_right (a b : Bool) :
    c5EdgeBit a b * c5EdgeBit a (!b) = c5ZSign a := by
  cases a <;> cases b <;> simp [c5EdgeBit, c5ZSign]

private lemma c5EdgeBit_mul_not_left (a b : Bool) :
    c5EdgeBit a b * c5EdgeBit (!a) b = c5ZSign b := by
  cases a <;> cases b <;> simp [c5EdgeBit, c5ZSign]

private lemma c5Sign_star (x : Fin 5 → Bool) : star (c5Sign x) = c5Sign x := by
  simp only [c5Sign, star_mul, c5EdgeBit_star]
  ring

private lemma c5Sign_sq (x : Fin 5 → Bool) : c5Sign x * c5Sign x = 1 := by
  have h : c5Sign x * c5Sign x =
      (c5EdgeBit (x 0) (x 1) * c5EdgeBit (x 0) (x 1)) *
      (c5EdgeBit (x 1) (x 2) * c5EdgeBit (x 1) (x 2)) *
      (c5EdgeBit (x 2) (x 3) * c5EdgeBit (x 2) (x 3)) *
      (c5EdgeBit (x 3) (x 4) * c5EdgeBit (x 3) (x 4)) *
      (c5EdgeBit (x 4) (x 0) * c5EdgeBit (x 4) (x 0)) := by
    simp only [c5Sign]
    ring
  rw [h, c5EdgeBit_sq, c5EdgeBit_sq, c5EdgeBit_sq, c5EdgeBit_sq, c5EdgeBit_sq]
  ring

private lemma c5Sign_shift (r : Fin 5) (x : Fin 5 → Bool) :
    c5Sign x =
      c5EdgeBit (x r) (x (r + 1)) * c5EdgeBit (x (r + 1)) (x (r + 2)) *
      c5EdgeBit (x (r + 2)) (x (r + 3)) * c5EdgeBit (x (r + 3)) (x (r + 4)) *
      c5EdgeBit (x (r + 4)) (x r) := by
  fin_cases r <;> (simp [c5Sign]; try ring)

private lemma c5InvSqrt32_mul_star : c5InvSqrt32 * star c5InvSqrt32 = (32 : ℂ)⁻¹ := by
  unfold c5InvSqrt32
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 32)]
  norm_num

private lemma c5InvSqrt2_conj : (starRingEnd ℂ) c5InvSqrt2 = c5InvSqrt2 := by
  unfold c5InvSqrt2
  rw [map_inv₀, Complex.conj_ofReal]

private lemma c5InvSqrt2_sq : c5InvSqrt2 * c5InvSqrt2 = (2 : ℂ)⁻¹ := by
  unfold c5InvSqrt2
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma c5InvSqrt2_pow_two : c5InvSqrt2 ^ 2 = (2 : ℂ)⁻¹ := by
  rw [sq, c5InvSqrt2_sq]

private lemma c5Rho_apply (x y : Fin 5 → Bool) :
    c5Rho x y = (32 : ℂ)⁻¹ * (c5Sign x * c5Sign y) := by
  simp only [c5Rho, Matrix.vecMulVec_apply, Pi.star_apply, c5Psi, star_mul, c5Sign_star]
  rw [← c5InvSqrt32_mul_star]
  ring

private lemma c5Rho_trace : (∑ x : Fin 5 → Bool, c5Rho x x) = 1 := by
  have hterm : ∀ x : Fin 5 → Bool, c5Rho x x = (32 : ℂ)⁻¹ := by
    intro x
    rw [c5Rho_apply, c5Sign_sq, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, nsmul_eq_mul]
  norm_num

private lemma fin5_add_ne (r a b : Fin 5) (h : a ≠ b) : r + a ≠ r + b :=
  fun heq => h (add_left_cancel heq)

private lemma cstar_nonneg_posSemidef (D : CStarMatrix Bool Bool ℂ) (h : 0 ≤ D) :
    (D : Matrix Bool Bool ℂ).PosSemidef := by
  have hmem := StarOrderedRing.nonneg_iff.mp h
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ hmem
  · rintro _ ⟨B, rfl⟩
    exact Matrix.posSemidef_conjTranspose_mul_self (B : Matrix Bool Bool ℂ)
  · exact Matrix.PosSemidef.zero
  · intro x y _ _ hx hy
    exact hx.add hy

private lemma cstar_trace_bool (D : CStarMatrix Bool Bool ℂ) (h : Matrix.trace D = 1) :
    D true true + D false false = 1 := by
  simpa [Matrix.trace, Matrix.diag, Fintype.sum_bool] using h

private def pauliZExp (D : Matrix Bool Bool ℂ) : ℂ :=
  D false false - D true true

private def pauliXExp (D : Matrix Bool Bool ℂ) : ℂ :=
  D false true + D true false

private lemma pauliZExp_im (D : CStarMatrix Bool Bool ℂ) (h0 : 0 ≤ D) :
    (pauliZExp D).im = 0 := by
  have hH : (D : Matrix Bool Bool ℂ).IsHermitian := (cstar_nonneg_posSemidef D h0).isHermitian
  have hf : (starRingEnd ℂ) (D false false) = D false false := hH.apply false false
  have ht : (starRingEnd ℂ) (D true true) = D true true := hH.apply true true
  have hfi : (D false false).im = 0 := Complex.conj_eq_iff_im.mp hf
  have hti : (D true true).im = 0 := Complex.conj_eq_iff_im.mp ht
  simp [pauliZExp, hfi, hti]

private lemma pauliXExp_im (D : CStarMatrix Bool Bool ℂ) (h0 : 0 ≤ D) :
    (pauliXExp D).im = 0 := by
  have hH : (D : Matrix Bool Bool ℂ).IsHermitian := (cstar_nonneg_posSemidef D h0).isHermitian
  have htf : (starRingEnd ℂ) (D false true) = D true false := hH.apply true false
  unfold pauliXExp
  rw [← htf]
  simp

private lemma pauli_bloch_bound (D : CStarMatrix Bool Bool ℂ) (h0 : 0 ≤ D)
    (htr : Matrix.trace D = 1) :
    (pauliZExp D).re ^ 2 + (pauliXExp D).re ^ 2 ≤ 1 := by
  have hpsd : (D : Matrix Bool Bool ℂ).PosSemidef := cstar_nonneg_posSemidef D h0
  have hH : (D : Matrix Bool Bool ℂ).IsHermitian := hpsd.isHermitian
  have htf : (starRingEnd ℂ) (D false true) = D true false := hH.apply true false
  have htr_re : (D false false).re + (D true true).re = 1 := by
    have h1 : D false false + D true true = 1 := by
      simpa [Matrix.trace, Matrix.diag, Fintype.sum_bool, add_comm] using htr
    have h2 := congrArg Complex.re h1
    simpa using h2
  have hquad : ∀ t : ℝ, 0 ≤ (D false false).re * t ^ 2 + 2 * (D false true).re * t + (D true true).re := by
    intro t
    have hq := hpsd.re_dotProduct_nonneg (fun b => if b then (1 : ℂ) else (t : ℂ))
    have hcalc : RCLike.re (star (fun b => if b then (1 : ℂ) else (t : ℂ)) ⬝ᵥ
        (D : Matrix Bool Bool ℂ).mulVec (fun b => if b then (1 : ℂ) else (t : ℂ))) =
        (D false false).re * t ^ 2 + 2 * (D false true).re * t + (D true true).re := by
      simp [dotProduct, Matrix.mulVec, ← htf, RCLike.re_to_complex]
      ring
    linarith
  have ha_nonneg : 0 ≤ (D false false).re := by
    have hq := hpsd.re_dotProduct_nonneg (fun b => if b then (0 : ℂ) else (1 : ℂ))
    have hcalc : RCLike.re (star (fun b => if b then (0 : ℂ) else (1 : ℂ)) ⬝ᵥ
        (D : Matrix Bool Bool ℂ).mulVec (fun b => if b then (0 : ℂ) else (1 : ℂ))) =
        (D false false).re := by
      simp [dotProduct, Matrix.mulVec, RCLike.re_to_complex]
    linarith
  have hdet : (D false true).re ^ 2 ≤ (D false false).re * (D true true).re := by
    by_cases ha : (D false false).re = 0
    · have hx : (D false true).re = 0 := by
        by_contra hne
        have h1 := hquad (-((D true true).re + 1) / (2 * (D false true).re))
        rw [ha, zero_mul, zero_add] at h1
        have h2 : 2 * (D false true).re * (-((D true true).re + 1) / (2 * (D false true).re)) =
            -((D true true).re + 1) := by
          field_simp [hne]
        linarith
      rw [ha, hx]
      norm_num
    · have hapos : 0 < (D false false).re := lt_of_le_of_ne ha_nonneg (Ne.symm ha)
      have h1 := hquad (-(D false true).re / (D false false).re)
      have h2 : (D false false).re * (-(D false true).re / (D false false).re) ^ 2 +
          2 * (D false true).re * (-(D false true).re / (D false false).re) + (D true true).re =
          ((D false false).re * (D true true).re - (D false true).re ^ 2) / (D false false).re := by
        field_simp [ne_of_gt hapos]
        ring
      rw [h2] at h1
      have h3 := (div_nonneg_iff.mp h1).resolve_right (fun h => by linarith)
      linarith [h3.1]
  have hz : (pauliZExp D).re = (D false false).re - (D true true).re := by
    simp [pauliZExp]
  have hx : (pauliXExp D).re = 2 * (D false true).re := by
    unfold pauliXExp
    rw [← htf]
    simp
    ring
  rw [hz, hx]
  nlinarith

private lemma pauli_witness_product_bound (z0 z1 x1 z2 x2 z3 : ℝ)
    (h0 : z0 ^ 2 ≤ 1) (h1 : z1 ^ 2 + x1 ^ 2 ≤ 1) (h2 : z2 ^ 2 + x2 ^ 2 ≤ 1) (h3 : z3 ^ 2 ≤ 1) :
    z0 * x1 * z2 + z1 * x2 * z3 ≤ 1 := by
  have hz0 : |z0| ≤ 1 := by nlinarith [sq_abs z0, abs_nonneg z0]
  have hz3 : |z3| ≤ 1 := by nlinarith [sq_abs z3, abs_nonneg z3]
  have ha : z0 * x1 * z2 ≤ |x1| * |z2| := by
    calc
      z0 * x1 * z2 ≤ |z0 * x1 * z2| := le_abs_self _
      _ = |z0| * (|x1| * |z2|) := by rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ 1 * (|x1| * |z2|) := by gcongr
      _ = |x1| * |z2| := one_mul _
  have hb : z1 * x2 * z3 ≤ |z1| * |x2| := by
    calc
      z1 * x2 * z3 ≤ |z1 * x2 * z3| := le_abs_self _
      _ = (|z1| * |x2|) * |z3| := by rw [abs_mul, abs_mul]
      _ ≤ (|z1| * |x2|) * 1 := by gcongr
      _ = |z1| * |x2| := mul_one _
  have hab1 : 2 * (|x1| * |z2|) ≤ x1 ^ 2 + z2 ^ 2 := by
    nlinarith [sq_nonneg (|x1| - |z2|), sq_abs x1, sq_abs z2]
  have hab2 : 2 * (|z1| * |x2|) ≤ z1 ^ 2 + x2 ^ 2 := by
    nlinarith [sq_nonneg (|z1| - |x2|), sq_abs z1, sq_abs x2]
  linarith

private lemma c5_marginal_one_not_sep (J : Finset (Fin 5)) (hJ : J.card = 1) :
    ¬ (∃ (k : ℕ) (p : Fin k → ℝ)
        (σ : Fin k → {v : Fin 5 // v ∉ J} → {D : CStarMatrix Bool Bool ℂ // 0 ≤ D ∧ Matrix.trace D = 1}),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
          ∀ x y : {v : Fin 5 // v ∉ J} → Bool,
            (∑ z : J → Bool,
              c5Rho (fun v => if h : v ∈ J then z ⟨v, h⟩ else x ⟨v, h⟩)
                (fun v => if h : v ∈ J then z ⟨v, h⟩ else y ⟨v, h⟩)) =
              ∑ j, (p j : ℂ) * ∏ v, (σ j v).val (x v) (y v)) := by
  obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hJ
  rintro ⟨k, p, σ, hp0, hpsum, hdecomp⟩
  let V := {v : Fin 5 // v ∉ ({r} : Finset (Fin 5))}
  have hmem : ∀ d : Fin 5, d ≠ 0 → r + d ∉ ({r} : Finset (Fin 5)) := by
    intro d hd
    simp only [Finset.mem_singleton]
    have hne := fin5_add_ne r d 0 hd
    simpa using hne
  let v0 : V := ⟨r + 1, hmem 1 (by decide)⟩
  let v1 : V := ⟨r + 2, hmem 2 (by decide)⟩
  let v2 : V := ⟨r + 3, hmem 3 (by decide)⟩
  let v3 : V := ⟨r + 4, hmem 4 (by decide)⟩
  have hVuniv : (Finset.univ : Finset V) = {v0, v1, v2, v3} := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hne : u ≠ r := by simpa [Finset.mem_singleton] using hu
    have hd : u - r ≠ 0 := sub_ne_zero.mpr hne
    have hcases : u - r = 1 ∨ u - r = 2 ∨ u - r = 3 ∨ u - r = 4 := by
      generalize u - r = d at hd ⊢
      fin_cases d <;> simp_all
    rcases hcases with h | h | h | h
    · left; apply Subtype.ext; exact sub_eq_iff_eq_add'.mp h
    · right; left; apply Subtype.ext; exact sub_eq_iff_eq_add'.mp h
    · right; right; left; apply Subtype.ext; exact sub_eq_iff_eq_add'.mp h
    · right; right; right; apply Subtype.ext; exact sub_eq_iff_eq_add'.mp h
  have h01 : v0 ≠ v1 := fun h => fin5_add_ne r 1 2 (by decide) (congrArg Subtype.val h)
  have h02 : v0 ≠ v2 := fun h => fin5_add_ne r 1 3 (by decide) (congrArg Subtype.val h)
  have h03 : v0 ≠ v3 := fun h => fin5_add_ne r 1 4 (by decide) (congrArg Subtype.val h)
  have h12 : v1 ≠ v2 := fun h => fin5_add_ne r 2 3 (by decide) (congrArg Subtype.val h)
  have h13 : v1 ≠ v3 := fun h => fin5_add_ne r 2 4 (by decide) (congrArg Subtype.val h)
  have h23 : v2 ≠ v3 := fun h => fin5_add_ne r 3 4 (by decide) (congrArg Subtype.val h)
  let flip : V → (V → Bool) → (V → Bool) := fun u x => Function.update x u (!x u)
  let marg : Matrix (V → Bool) (V → Bool) ℂ := fun x y =>
    ∑ z : ({r} : Finset (Fin 5)) → Bool,
      c5Rho (fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else x ⟨v, h⟩)
        (fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else y ⟨v, h⟩)
  let trK1 : Matrix (V → Bool) (V → Bool) ℂ → ℂ := fun M =>
    ∑ x : V → Bool, c5ZSign (x v0) * c5ZSign (x v2) * M x (flip v1 x)
  let trK2 : Matrix (V → Bool) (V → Bool) ℂ → ℂ := fun M =>
    ∑ x : V → Bool, c5ZSign (x v1) * c5ZSign (x v3) * M x (flip v2 x)
  have hM_K1 : trK1 marg = 1 := by
    have hinner : ∀ (x : V → Bool) (z : ({r} : Finset (Fin 5)) → Bool),
        c5ZSign (x v0) * c5ZSign (x v2) *
          c5Rho (fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else x ⟨v, h⟩)
            (fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else flip v1 x ⟨v, h⟩) =
          (32 : ℂ)⁻¹ := by
      intro x z
      let gx : Fin 5 → Bool := fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else x ⟨v, h⟩
      let gy : Fin 5 → Bool := fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else flip v1 x ⟨v, h⟩
      have hr : gy r = gx r := by simp [gx, gy]
      have h_r1 : gx (r + 1) = x v0 ∧ gy (r + 1) = x v0 := by
        simp [gx, gy, flip, v0, h01]
      have h_r2 : gx (r + 2) = x v1 ∧ gy (r + 2) = !x v1 := by
        simp [gx, gy, flip, v1]
      have h_r3 : gx (r + 3) = x v2 ∧ gy (r + 3) = x v2 := by
        simp [gx, gy, flip, v2, h12.symm]
      have h_r4 : gx (r + 4) = x v3 ∧ gy (r + 4) = x v3 := by
        simp [gx, gy, flip, v3, h13.symm]
      have hsign : c5Sign gx * c5Sign gy = c5ZSign (x v0) * c5ZSign (x v2) := by
        rw [c5Sign_shift r gx, c5Sign_shift r gy, hr, h_r1.1, h_r1.2, h_r2.1, h_r2.2,
          h_r3.1, h_r3.2, h_r4.1, h_r4.2]
        calc
          c5EdgeBit (gx r) (x v0) * c5EdgeBit (x v0) (x v1) * c5EdgeBit (x v1) (x v2) *
              c5EdgeBit (x v2) (x v3) * c5EdgeBit (x v3) (gx r) *
            (c5EdgeBit (gx r) (x v0) * c5EdgeBit (x v0) (!x v1) * c5EdgeBit (!x v1) (x v2) *
              c5EdgeBit (x v2) (x v3) * c5EdgeBit (x v3) (gx r))
              = (c5EdgeBit (gx r) (x v0) * c5EdgeBit (gx r) (x v0)) *
                (c5EdgeBit (x v0) (x v1) * c5EdgeBit (x v0) (!x v1)) *
                (c5EdgeBit (x v1) (x v2) * c5EdgeBit (!x v1) (x v2)) *
                (c5EdgeBit (x v2) (x v3) * c5EdgeBit (x v2) (x v3)) *
                (c5EdgeBit (x v3) (gx r) * c5EdgeBit (x v3) (gx r)) := by ring
          _ = 1 * c5ZSign (x v0) * c5ZSign (x v2) * 1 * 1 := by
                rw [c5EdgeBit_sq, c5EdgeBit_mul_not_right, c5EdgeBit_mul_not_left,
                  c5EdgeBit_sq, c5EdgeBit_sq]
          _ = c5ZSign (x v0) * c5ZSign (x v2) := by ring
      show c5ZSign (x v0) * c5ZSign (x v2) * c5Rho gx gy = (32 : ℂ)⁻¹
      rw [c5Rho_apply, hsign]
      calc
        c5ZSign (x v0) * c5ZSign (x v2) * ((32 : ℂ)⁻¹ * (c5ZSign (x v0) * c5ZSign (x v2)))
            = (32 : ℂ)⁻¹ * ((c5ZSign (x v0) * c5ZSign (x v0)) * (c5ZSign (x v2) * c5ZSign (x v2))) := by ring
        _ = (32 : ℂ)⁻¹ := by rw [c5ZSign_sq, c5ZSign_sq]; ring
    have hcardV : Fintype.card V = 4 := by
      rw [← Finset.card_univ, hVuniv]
      simp [h01, h02, h03, h12, h13, h23]
    have hcardJ : Fintype.card ({r} : Finset (Fin 5)) = 1 := by simp
    have hrew : trK1 marg = ∑ _x : V → Bool, ∑ _z : ({r} : Finset (Fin 5)) → Bool, (32 : ℂ)⁻¹ := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      change c5ZSign (x v0) * c5ZSign (x v2) * ∑ z : ({r} : Finset (Fin 5)) → Bool,
          c5Rho (fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else x ⟨v, h⟩)
            (fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else flip v1 x ⟨v, h⟩) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun z _ => hinner x z)
    rw [hrew]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, hcardV, hcardJ, nsmul_eq_mul]
    norm_num
  have hM_K2 : trK2 marg = 1 := by
    have hinner : ∀ (x : V → Bool) (z : ({r} : Finset (Fin 5)) → Bool),
        c5ZSign (x v1) * c5ZSign (x v3) *
          c5Rho (fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else x ⟨v, h⟩)
            (fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else flip v2 x ⟨v, h⟩) =
          (32 : ℂ)⁻¹ := by
      intro x z
      let gx : Fin 5 → Bool := fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else x ⟨v, h⟩
      let gy : Fin 5 → Bool := fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else flip v2 x ⟨v, h⟩
      have hr : gy r = gx r := by simp [gx, gy]
      have h_r1 : gx (r + 1) = x v0 ∧ gy (r + 1) = x v0 := by
        simp [gx, gy, flip, v0, h02]
      have h_r2 : gx (r + 2) = x v1 ∧ gy (r + 2) = x v1 := by
        simp [gx, gy, flip, v1, h12]
      have h_r3 : gx (r + 3) = x v2 ∧ gy (r + 3) = !x v2 := by
        simp [gx, gy, flip, v2]
      have h_r4 : gx (r + 4) = x v3 ∧ gy (r + 4) = x v3 := by
        simp [gx, gy, flip, v3, h23.symm]
      have hsign : c5Sign gx * c5Sign gy = c5ZSign (x v1) * c5ZSign (x v3) := by
        rw [c5Sign_shift r gx, c5Sign_shift r gy, hr, h_r1.1, h_r1.2, h_r2.1, h_r2.2,
          h_r3.1, h_r3.2, h_r4.1, h_r4.2]
        calc
          c5EdgeBit (gx r) (x v0) * c5EdgeBit (x v0) (x v1) * c5EdgeBit (x v1) (x v2) *
              c5EdgeBit (x v2) (x v3) * c5EdgeBit (x v3) (gx r) *
            (c5EdgeBit (gx r) (x v0) * c5EdgeBit (x v0) (x v1) * c5EdgeBit (x v1) (!x v2) *
              c5EdgeBit (!x v2) (x v3) * c5EdgeBit (x v3) (gx r))
              = (c5EdgeBit (gx r) (x v0) * c5EdgeBit (gx r) (x v0)) *
                (c5EdgeBit (x v0) (x v1) * c5EdgeBit (x v0) (x v1)) *
                (c5EdgeBit (x v1) (x v2) * c5EdgeBit (x v1) (!x v2)) *
                (c5EdgeBit (x v2) (x v3) * c5EdgeBit (!x v2) (x v3)) *
                (c5EdgeBit (x v3) (gx r) * c5EdgeBit (x v3) (gx r)) := by ring
          _ = 1 * 1 * c5ZSign (x v1) * c5ZSign (x v3) * 1 := by
                rw [c5EdgeBit_sq, c5EdgeBit_sq, c5EdgeBit_mul_not_right, c5EdgeBit_mul_not_left,
                  c5EdgeBit_sq]
          _ = c5ZSign (x v1) * c5ZSign (x v3) := by ring
      show c5ZSign (x v1) * c5ZSign (x v3) * c5Rho gx gy = (32 : ℂ)⁻¹
      rw [c5Rho_apply, hsign]
      calc
        c5ZSign (x v1) * c5ZSign (x v3) * ((32 : ℂ)⁻¹ * (c5ZSign (x v1) * c5ZSign (x v3)))
            = (32 : ℂ)⁻¹ * ((c5ZSign (x v1) * c5ZSign (x v1)) * (c5ZSign (x v3) * c5ZSign (x v3))) := by ring
        _ = (32 : ℂ)⁻¹ := by rw [c5ZSign_sq, c5ZSign_sq]; ring
    have hcardV : Fintype.card V = 4 := by
      rw [← Finset.card_univ, hVuniv]
      simp [h01, h02, h03, h12, h13, h23]
    have hcardJ : Fintype.card ({r} : Finset (Fin 5)) = 1 := by simp
    have hrew : trK2 marg = ∑ _x : V → Bool, ∑ _z : ({r} : Finset (Fin 5)) → Bool, (32 : ℂ)⁻¹ := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      change c5ZSign (x v1) * c5ZSign (x v3) * ∑ z : ({r} : Finset (Fin 5)) → Bool,
          c5Rho (fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else x ⟨v, h⟩)
            (fun v => if h : v ∈ ({r} : Finset (Fin 5)) then z ⟨v, h⟩ else flip v2 x ⟨v, h⟩) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun z _ => hinner x z)
    rw [hrew]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, hcardV, hcardJ, nsmul_eq_mul]
    norm_num
  have hprod_K1 : ∀ j : Fin k,
      trK1 (fun x y => ∏ v : V, (σ j v).val (x v) (y v)) =
        pauliZExp (σ j v0).val * pauliXExp (σ j v1).val * pauliZExp (σ j v2).val := by
    intro j
    let f : V → Bool → ℂ := fun v b =>
      if v = v0 then c5ZSign b * (σ j v).val b b
      else if v = v1 then (σ j v).val b (!b)
      else if v = v2 then c5ZSign b * (σ j v).val b b
      else (σ j v).val b b
    have hterm : ∀ x : V → Bool,
        c5ZSign (x v0) * c5ZSign (x v2) * ∏ v : V, (σ j v).val (x v) (flip v1 x v) =
          ∏ v : V, f v (x v) := by
      intro x
      rw [hVuniv]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true, f, flip,
        Function.update_self, Function.update_of_ne h01, Function.update_of_ne h12.symm,
        Function.update_of_ne h13.symm, ite_true, ite_false, h01.symm, h02.symm, h03.symm,
        h12.symm, h13.symm, h23.symm]
      ring
    have hsum : trK1 (fun x y => ∏ v : V, (σ j v).val (x v) (y v)) =
        ∏ v : V, ∑ b : Bool, f v b := by
      dsimp only [trK1]
      rw [Finset.sum_congr rfl (fun x _ => hterm x)]
      exact (Fintype.prod_sum f).symm
    rw [hsum, hVuniv]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true, f, ite_true, ite_false,
      h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, Fintype.sum_bool, c5ZSign,
      Bool.false_eq_true, Bool.not_true, Bool.not_false]
    have htr3 : (σ j v3).val true true + (σ j v3).val false false = 1 :=
      cstar_trace_bool (σ j v3).val (σ j v3).property.2
    rw [htr3, mul_one]
    unfold pauliZExp pauliXExp
    ring
  have hprod_K2 : ∀ j : Fin k,
      trK2 (fun x y => ∏ v : V, (σ j v).val (x v) (y v)) =
        pauliZExp (σ j v1).val * pauliXExp (σ j v2).val * pauliZExp (σ j v3).val := by
    intro j
    let f : V → Bool → ℂ := fun v b =>
      if v = v1 then c5ZSign b * (σ j v).val b b
      else if v = v2 then (σ j v).val b (!b)
      else if v = v3 then c5ZSign b * (σ j v).val b b
      else (σ j v).val b b
    have hterm : ∀ x : V → Bool,
        c5ZSign (x v1) * c5ZSign (x v3) * ∏ v : V, (σ j v).val (x v) (flip v2 x v) =
          ∏ v : V, f v (x v) := by
      intro x
      rw [hVuniv]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true, f, flip,
        Function.update_self, Function.update_of_ne h02, Function.update_of_ne h12,
        Function.update_of_ne h23.symm, ite_true, ite_false,
        h12.symm, h13.symm, h23.symm]
      ring
    have hsum : trK2 (fun x y => ∏ v : V, (σ j v).val (x v) (y v)) =
        ∏ v : V, ∑ b : Bool, f v b := by
      dsimp only [trK2]
      rw [Finset.sum_congr rfl (fun x _ => hterm x)]
      exact (Fintype.prod_sum f).symm
    rw [hsum, hVuniv]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      h01, h02, h03, h12, h13, h23, or_self, not_false_eq_true, f, ite_true, ite_false,
      h12.symm, h13.symm, h23.symm, Fintype.sum_bool, c5ZSign,
      Bool.false_eq_true, Bool.not_true, Bool.not_false]
    have htr0 : (σ j v0).val true true + (σ j v0).val false false = 1 :=
      cstar_trace_bool (σ j v0).val (σ j v0).property.2
    rw [htr0, one_mul]
    unfold pauliZExp pauliXExp
    ring
  have hlin : trK1 marg + trK2 marg =
      ∑ j : Fin k, (p j : ℂ) *
        (pauliZExp (σ j v0).val * pauliXExp (σ j v1).val * pauliZExp (σ j v2).val +
         pauliZExp (σ j v1).val * pauliXExp (σ j v2).val * pauliZExp (σ j v3).val) := by
    have h1 : trK1 marg = ∑ j : Fin k, (p j : ℂ) *
        (pauliZExp (σ j v0).val * pauliXExp (σ j v1).val * pauliZExp (σ j v2).val) := by
      calc
        trK1 marg = ∑ x : V → Bool, c5ZSign (x v0) * c5ZSign (x v2) *
            ∑ j : Fin k, (p j : ℂ) * ∏ v : V, (σ j v).val (x v) (flip v1 x v) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← hdecomp x (flip v1 x)]
        _ = ∑ j : Fin k, (p j : ℂ) * trK1 (fun x y => ∏ v : V, (σ j v).val (x v) (y v)) := by
          simp only [Finset.mul_sum, trK1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => by ring))
        _ = _ := by
          refine Finset.sum_congr rfl (fun j _ => by rw [hprod_K1 j])
    have h2 : trK2 marg = ∑ j : Fin k, (p j : ℂ) *
        (pauliZExp (σ j v1).val * pauliXExp (σ j v2).val * pauliZExp (σ j v3).val) := by
      calc
        trK2 marg = ∑ x : V → Bool, c5ZSign (x v1) * c5ZSign (x v3) *
            ∑ j : Fin k, (p j : ℂ) * ∏ v : V, (σ j v).val (x v) (flip v2 x v) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [← hdecomp x (flip v2 x)]
        _ = ∑ j : Fin k, (p j : ℂ) * trK2 (fun x y => ∏ v : V, (σ j v).val (x v) (y v)) := by
          simp only [Finset.mul_sum, trK2]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun x _ => by ring))
        _ = _ := by
          refine Finset.sum_congr rfl (fun j _ => by rw [hprod_K2 j])
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have h2_eq : (2 : ℝ) = ∑ j : Fin k, p j *
      ((pauliZExp (σ j v0).val).re * (pauliXExp (σ j v1).val).re * (pauliZExp (σ j v2).val).re +
       (pauliZExp (σ j v1).val).re * (pauliXExp (σ j v2).val).re * (pauliZExp (σ j v3).val).re) := by
    have hre := congrArg Complex.re hlin
    rw [hM_K1, hM_K2] at hre
    have h2c : ((1 : ℂ) + 1).re = 2 := by norm_num
    rw [h2c, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hz0i := pauliZExp_im (σ j v0).val (σ j v0).property.1
    have hx1i := pauliXExp_im (σ j v1).val (σ j v1).property.1
    have hz1i := pauliZExp_im (σ j v1).val (σ j v1).property.1
    have hx2i := pauliXExp_im (σ j v2).val (σ j v2).property.1
    have hz2i := pauliZExp_im (σ j v2).val (σ j v2).property.1
    have hz3i := pauliZExp_im (σ j v3).val (σ j v3).property.1
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      hz0i, hx1i, hz1i, hx2i, hz2i, hz3i]
  have hle : ∑ j : Fin k, p j *
      ((pauliZExp (σ j v0).val).re * (pauliXExp (σ j v1).val).re * (pauliZExp (σ j v2).val).re +
       (pauliZExp (σ j v1).val).re * (pauliXExp (σ j v2).val).re * (pauliZExp (σ j v3).val).re) ≤
      ∑ j : Fin k, p j := by
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hb0 := pauli_bloch_bound (σ j v0).val (σ j v0).property.1 (σ j v0).property.2
    have hb1 := pauli_bloch_bound (σ j v1).val (σ j v1).property.1 (σ j v1).property.2
    have hb2 := pauli_bloch_bound (σ j v2).val (σ j v2).property.1 (σ j v2).property.2
    have hb3 := pauli_bloch_bound (σ j v3).val (σ j v3).property.1 (σ j v3).property.2
    have hbd := pauli_witness_product_bound
      (pauliZExp (σ j v0).val).re (pauliZExp (σ j v1).val).re (pauliXExp (σ j v1).val).re
      (pauliZExp (σ j v2).val).re (pauliXExp (σ j v2).val).re (pauliZExp (σ j v3).val).re
      (by nlinarith) hb1 hb2 (by nlinarith)
    calc
      p j * _ ≤ p j * 1 := mul_le_mul_of_nonneg_left hbd (hp0 j)
      _ = p j := mul_one _
  linarith

private lemma c5_not_sep :
    ¬ (∃ (k : ℕ) (p : Fin k → ℝ)
        (σ : Fin k → Fin 5 → {D : CStarMatrix Bool Bool ℂ // 0 ≤ D ∧ Matrix.trace D = 1}),
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
          ∀ x y : Fin 5 → Bool,
            c5Rho x y = ∑ j, (p j : ℂ) * ∏ v, (σ j v).val (x v) (y v)) := by
  rintro ⟨k, p, σ, hp0, hpsum, hdecomp⟩
  apply c5_marginal_one_not_sep ({0} : Finset (Fin 5)) (by simp)
  refine ⟨k, p, fun j v => σ j v.val, hp0, hpsum, ?_⟩
  intro x y
  have hterm : ∀ z : ({0} : Finset (Fin 5)) → Bool,
      c5Rho (fun v => if h : v ∈ ({0} : Finset (Fin 5)) then z ⟨v, h⟩ else x ⟨v, h⟩)
        (fun v => if h : v ∈ ({0} : Finset (Fin 5)) then z ⟨v, h⟩ else y ⟨v, h⟩) =
        ∑ j : Fin k, (p j : ℂ) *
          ((∏ v : {v : Fin 5 // v ∉ ({0} : Finset (Fin 5))}, (σ j v.val).val (x v) (y v)) *
            (∏ v : ({0} : Finset (Fin 5)), (σ j v.val).val (z v) (z v))) := by
    intro z
    rw [hdecomp]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin 5 => v ∉ ({0} : Finset (Fin 5)))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine Finset.prod_bij (fun (v : Fin 5) (hv : v ∈ Finset.univ.filter (fun v => v ∉ ({0} : Finset (Fin 5)))) =>
          (⟨v, (Finset.mem_filter.mp hv).2⟩ : {v : Fin 5 // v ∉ ({0} : Finset (Fin 5))})) ?_ ?_ ?_ ?_
      · intro v _; exact Finset.mem_univ _
      · intro v1 _ v2 _ h; exact congrArg Subtype.val h
      · intro ⟨v, hv⟩ _; exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      · intro v hv
        have hnot : v ∉ ({0} : Finset (Fin 5)) := (Finset.mem_filter.mp hv).2
        simp [hnot]
    · refine Finset.prod_bij (fun (v : Fin 5) (hv : v ∈ Finset.univ.filter (fun v => ¬ v ∉ ({0} : Finset (Fin 5)))) =>
          (⟨v, of_not_not (Finset.mem_filter.mp hv).2⟩ : ({0} : Finset (Fin 5)))) ?_ ?_ ?_ ?_
      · intro v _; exact Finset.mem_univ _
      · intro v1 _ v2 _ h; exact congrArg Subtype.val h
      · intro ⟨v, hv⟩ _; exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr hv⟩, rfl⟩
      · intro v hv
        have hmem : v ∈ ({0} : Finset (Fin 5)) := of_not_not (Finset.mem_filter.mp hv).2
        simp [hmem]
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  have htr : ∑ z : ({0} : Finset (Fin 5)) → Bool, ∏ v : ({0} : Finset (Fin 5)), (σ j v.val).val (z v) (z v) = 1 := by
    rw [← Fintype.prod_sum (fun (v : ({0} : Finset (Fin 5))) (b : Bool) => (σ j v.val).val b b)]
    refine Finset.prod_eq_one (fun v _ => ?_)
    exact (σ j v.val).property.2
  rw [htr, mul_one]

private noncomputable def pureQubitState (u : Bool → ℂ) (hu : ∑ b : Bool, u b * star (u b) = 1) :
    {D : CStarMatrix Bool Bool ℂ // 0 ≤ D ∧ Matrix.trace D = 1} :=
  ⟨Matrix.vecMulVec u (star u), by
    refine ⟨?_, ?_⟩
    · let D : CStarMatrix Bool Bool ℂ := Matrix.vecMulVec u (star u)
      have hproj : star D * D = D := by
        ext a b
        show (∑ c : Bool, star (D c a) * D c b) = D a b
        simp only [D, Matrix.vecMulVec_apply, Pi.star_apply, star_mul, star_star]
        have hre : (∑ c : Bool, u a * star (u c) * (u c * star (u b))) =
            (∑ c : Bool, u c * star (u c)) * (u a * star (u b)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun c _ => by ring)
        rw [hre, hu, one_mul]
      change 0 ≤ D
      rw [← hproj]
      exact star_mul_self_nonneg D
    · simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply] using hu⟩

private noncomputable def zPure (s : Bool) :
    {D : CStarMatrix Bool Bool ℂ // 0 ≤ D ∧ Matrix.trace D = 1} :=
  pureQubitState (fun b => if b = s then 1 else 0) (by cases s <;> simp)

private noncomputable def xPure (s : Bool) :
    {D : CStarMatrix Bool Bool ℂ // 0 ≤ D ∧ Matrix.trace D = 1} :=
  pureQubitState (fun b => if b && s then -c5InvSqrt2 else c5InvSqrt2) (by
    cases s <;> (simp [c5InvSqrt2_conj, c5InvSqrt2_sq]; try norm_num))

private noncomputable def yPure (s : Bool) :
    {D : CStarMatrix Bool Bool ℂ // 0 ≤ D ∧ Matrix.trace D = 1} :=
  pureQubitState (fun b => if b then (if s then -Complex.I else Complex.I) * c5InvSqrt2 else c5InvSqrt2) (by
    cases s <;> simp [c5InvSqrt2_conj] <;>
    · calc
        -(Complex.I * c5InvSqrt2 * (Complex.I * c5InvSqrt2)) + c5InvSqrt2 * c5InvSqrt2
            = (-(Complex.I * Complex.I) + 1) * (c5InvSqrt2 * c5InvSqrt2) := by ring
        _ = 1 := by rw [Complex.I_mul_I, c5InvSqrt2_sq]; norm_num)

private lemma zPure_val (s a b : Bool) :
    (zPure s).val a b = (2 : ℂ)⁻¹ * ((if a = b then 1 else 0) + c5ZSign s * (if a = b then c5ZSign a else 0)) := by
  cases s <;> cases a <;> cases b <;> simp [zPure, pureQubitState, Matrix.vecMulVec_apply, c5ZSign] <;> norm_num

private lemma xPure_val (s a b : Bool) :
    (xPure s).val a b = (2 : ℂ)⁻¹ * ((if a = b then 1 else 0) + c5ZSign s * (if a = !b then 1 else 0)) := by
  cases s <;> cases a <;> cases b <;>
    simp [xPure, pureQubitState, Matrix.vecMulVec_apply, c5ZSign, c5InvSqrt2_conj, c5InvSqrt2_sq]

private lemma yPure_val (s a b : Bool) :
    (yPure s).val a b =
      (2 : ℂ)⁻¹ * ((if a = b then 1 else 0) +
        c5ZSign s * (if a = !b then (if a then Complex.I else -Complex.I) else 0)) := by
  cases s <;> cases a <;> cases b <;>
    (simp [yPure, pureQubitState, Matrix.vecMulVec_apply, c5ZSign, c5InvSqrt2_conj];
     ring_nf;
     simp [c5InvSqrt2_pow_two, Complex.I_sq];
     try ring)

private def s0 (j : Fin 4) : Bool :=
  match j with | 0 => false | 1 => false | 2 => true | 3 => true

private def s1 (j : Fin 4) : Bool :=
  match j with | 0 => false | 1 => true | 2 => false | 3 => true

private def s2 (j : Fin 4) : Bool :=
  match j with | 0 => false | 1 => true | 2 => true | 3 => false

private lemma sum_four_pauli_mix (α0 β0 α1 β1 α2 β2 : ℂ) :
    (∑ j : Fin 4, ((1 / 4 : ℝ) : ℂ) *
      (((2 : ℂ)⁻¹ * (α0 + c5ZSign (s0 j) * β0)) *
       ((2 : ℂ)⁻¹ * (α1 + c5ZSign (s1 j) * β1)) *
       ((2 : ℂ)⁻¹ * (α2 + c5ZSign (s2 j) * β2)))) =
      (8 : ℂ)⁻¹ * (α0 * α1 * α2 + β0 * β1 * β2) := by
  simp only [Fin.sum_univ_four, s0, s1, s2, c5ZSign]
  norm_num
  ring

private lemma fin5_pair_classify (J : Finset (Fin 5)) (hJ : J.card = 2) :
    (∃ r : Fin 5, J = {r + 3, r + 4}) ∨ (∃ r : Fin 5, J = {r + 2, r + 4}) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hJ
  fin_cases a <;> fin_cases b
  all_goals first
    | exact absurd rfl hab
    | (left; exact ⟨0, by decide⟩)
    | (left; exact ⟨1, by decide⟩)
    | (left; exact ⟨2, by decide⟩)
    | (left; exact ⟨3, by decide⟩)
    | (left; exact ⟨4, by decide⟩)
    | (right; exact ⟨0, by decide⟩)
    | (right; exact ⟨1, by decide⟩)
    | (right; exact ⟨2, by decide⟩)
    | (right; exact ⟨3, by decide⟩)
    | (right; exact ⟨4, by decide⟩)

private lemma c5_marginal_adj_sep (r : Fin 5) :
    let J : Finset (Fin 5) := {r + 3, r + 4}
    ∃ (k : ℕ) (p : Fin k → ℝ)
      (σ : Fin k → {v : Fin 5 // v ∉ J} → {D : CStarMatrix Bool Bool ℂ // 0 ≤ D ∧ Matrix.trace D = 1}),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
        ∀ x y : {v : Fin 5 // v ∉ J} → Bool,
          (∑ z : J → Bool,
            c5Rho (fun v => if h : v ∈ J then z ⟨v, h⟩ else x ⟨v, h⟩)
              (fun v => if h : v ∈ J then z ⟨v, h⟩ else y ⟨v, h⟩)) =
            ∑ j, (p j : ℂ) * ∏ v, (σ j v).val (x v) (y v) := by
  intro J
  let V := {v : Fin 5 // v ∉ J}
  have hmem0 : r ∉ J := by
    simp only [J, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by simp, by simp⟩
  have hmem1 : r + 1 ∉ J := by
    simp only [J, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fin5_add_ne r 1 3 (by decide), fin5_add_ne r 1 4 (by decide)⟩
  have hmem2 : r + 2 ∉ J := by
    simp only [J, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fin5_add_ne r 2 3 (by decide), fin5_add_ne r 2 4 (by decide)⟩
  let v0 : V := ⟨r, hmem0⟩
  let v1 : V := ⟨r + 1, hmem1⟩
  let v2 : V := ⟨r + 2, hmem2⟩
  have h01 : v0 ≠ v1 := fun h => fin5_add_ne r 0 1 (by decide) (by rw [add_zero]; exact congrArg Subtype.val h)
  have h02 : v0 ≠ v2 := fun h => fin5_add_ne r 0 2 (by decide) (by rw [add_zero]; exact congrArg Subtype.val h)
  have h12 : v1 ≠ v2 := fun h => fin5_add_ne r 1 2 (by decide) (congrArg Subtype.val h)
  have hVuniv : (Finset.univ : Finset V) = {v0, v1, v2} := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hne3 : u ≠ r + 3 := fun h => hu (by simp [J, h])
    have hne4 : u ≠ r + 4 := fun h => hu (by simp [J, h])
    have hd3 : u - r ≠ 3 := fun h => hne3 (sub_eq_iff_eq_add'.mp h)
    have hd4 : u - r ≠ 4 := fun h => hne4 (sub_eq_iff_eq_add'.mp h)
    have hcases : u - r = 0 ∨ u - r = 1 ∨ u - r = 2 := by
      generalize u - r = d at hd3 hd4 ⊢
      fin_cases d <;> simp_all
    rcases hcases with h | h | h
    · left; apply Subtype.ext; exact sub_eq_zero.mp h
    · right; left; apply Subtype.ext; exact sub_eq_iff_eq_add'.mp h
    · right; right; apply Subtype.ext; exact sub_eq_iff_eq_add'.mp h
  let σ : Fin 4 → V → {D : CStarMatrix Bool Bool ℂ // 0 ≤ D ∧ Matrix.trace D = 1} := fun j v =>
    if v = v0 then zPure (s0 j) else if v = v1 then xPure (s1 j) else zPure (s2 j)
  refine ⟨4, fun _ => (1 / 4 : ℝ), σ, fun _ => by norm_num, by norm_num, ?_⟩
  intro x y
  have hrhs : (∑ j : Fin 4, ((1 / 4 : ℝ) : ℂ) * ∏ v : V, (σ j v).val (x v) (y v)) =
      (8 : ℂ)⁻¹ * ((if x v0 = y v0 then 1 else 0) * (if x v1 = y v1 then 1 else 0) * (if x v2 = y v2 then 1 else 0) +
        (if x v0 = y v0 then c5ZSign (x v0) else 0) * (if x v1 = !y v1 then 1 else 0) * (if x v2 = y v2 then c5ZSign (x v2) else 0)) := by
    have hprod : ∀ j : Fin 4, ∏ v : V, (σ j v).val (x v) (y v) =
        (zPure (s0 j)).val (x v0) (y v0) * (xPure (s1 j)).val (x v1) (y v1) * (zPure (s2 j)).val (x v2) (y v2) := by
      intro j
      rw [hVuniv]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        h01, h02, h12, or_self, not_false_eq_true, σ, ite_true, ite_false, h01.symm, h02.symm, h12.symm]
      ring
    simp only [hprod, zPure_val, xPure_val]
    exact sum_four_pauli_mix _ _ _ _ _ _
  rw [hrhs]
  have h3J : r + 3 ∈ J := by simp [J]
  have h4J : r + 4 ∈ J := by simp [J]
  let j3 : J := ⟨r + 3, h3J⟩
  let j4 : J := ⟨r + 4, h4J⟩
  have h34 : j3 ≠ j4 := fun h => fin5_add_ne r 3 4 (by decide) (congrArg Subtype.val h)
  let eJ : (J → Bool) ≃ Bool × Bool :=
    { toFun := fun z => (z j3, z j4)
      invFun := fun p u => if u = j3 then p.1 else p.2
      left_inv := fun z => by
        funext ⟨u, hu⟩
        have hcases : u = r + 3 ∨ u = r + 4 := by simpa [J] using hu
        rcases hcases with rfl | rfl
        · simp [j3]
        · simp [j3, j4, h34.symm]
      right_inv := fun ⟨a, b⟩ => by simp [h34.symm] }
  rw [← Equiv.sum_comp eJ.symm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hterm : ∀ b3 b4 : Bool,
      c5Rho (fun v => if h : v ∈ J then eJ.symm (b3, b4) ⟨v, h⟩ else x ⟨v, h⟩)
        (fun v => if h : v ∈ J then eJ.symm (b3, b4) ⟨v, h⟩ else y ⟨v, h⟩) =
        (32 : ℂ)⁻¹ *
          ((c5EdgeBit (x v0) (x v1) * c5EdgeBit (y v0) (y v1)) *
           (c5EdgeBit (x v1) (x v2) * c5EdgeBit (y v1) (y v2)) *
           (c5EdgeBit (x v2) b3 * c5EdgeBit (y v2) b3) *
           (c5EdgeBit b4 (x v0) * c5EdgeBit b4 (y v0))) := by
    intro b3 b4
    let gx : Fin 5 → Bool := fun v => if h : v ∈ J then eJ.symm (b3, b4) ⟨v, h⟩ else x ⟨v, h⟩
    let gy : Fin 5 → Bool := fun v => if h : v ∈ J then eJ.symm (b3, b4) ⟨v, h⟩ else y ⟨v, h⟩
    have h0x : gx r = x v0 := by simp [gx, hmem0, v0]
    have h1x : gx (r + 1) = x v1 := by simp [gx, hmem1, v1]
    have h2x : gx (r + 2) = x v2 := by simp [gx, hmem2, v2]
    have h3x : gx (r + 3) = b3 := by simp [gx, h3J, eJ, j3]
    have h4x : gx (r + 4) = b4 := by simp [gx, h4J, eJ, j3, j4]
    have h0y : gy r = y v0 := by simp [gy, hmem0, v0]
    have h1y : gy (r + 1) = y v1 := by simp [gy, hmem1, v1]
    have h2y : gy (r + 2) = y v2 := by simp [gy, hmem2, v2]
    have h3y : gy (r + 3) = b3 := by simp [gy, h3J, eJ, j3]
    have h4y : gy (r + 4) = b4 := by simp [gy, h4J, eJ, j3, j4]
    show c5Rho gx gy = _
    rw [c5Rho_apply, c5Sign_shift r gx, c5Sign_shift r gy,
      h0x, h1x, h2x, h3x, h4x, h0y, h1y, h2y, h3y, h4y]
    have hsq := c5EdgeBit_sq b3 b4
    calc
      (32 : ℂ)⁻¹ *
          (c5EdgeBit (x v0) (x v1) * c5EdgeBit (x v1) (x v2) * c5EdgeBit (x v2) b3 *
            c5EdgeBit b3 b4 * c5EdgeBit b4 (x v0) *
          (c5EdgeBit (y v0) (y v1) * c5EdgeBit (y v1) (y v2) * c5EdgeBit (y v2) b3 *
            c5EdgeBit b3 b4 * c5EdgeBit b4 (y v0)))
          = (32 : ℂ)⁻¹ *
            ((c5EdgeBit (x v0) (x v1) * c5EdgeBit (y v0) (y v1)) *
             (c5EdgeBit (x v1) (x v2) * c5EdgeBit (y v1) (y v2)) *
             (c5EdgeBit (x v2) b3 * c5EdgeBit (y v2) b3) *
             (c5EdgeBit b4 (x v0) * c5EdgeBit b4 (y v0)) *
             (c5EdgeBit b3 b4 * c5EdgeBit b3 b4)) := by ring
      _ = _ := by rw [hsq, mul_one]
  simp only [hterm]
  generalize x v0 = a0; generalize x v1 = a1; generalize x v2 = a2
  generalize y v0 = b0; generalize y v1 = b1; generalize y v2 = b2
  cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    simp [c5EdgeBit, c5ZSign] <;> norm_num

private lemma c5_marginal_nonadj_sep (r : Fin 5) :
    let J : Finset (Fin 5) := {r + 2, r + 4}
    ∃ (k : ℕ) (p : Fin k → ℝ)
      (σ : Fin k → {v : Fin 5 // v ∉ J} → {D : CStarMatrix Bool Bool ℂ // 0 ≤ D ∧ Matrix.trace D = 1}),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
        ∀ x y : {v : Fin 5 // v ∉ J} → Bool,
          (∑ z : J → Bool,
            c5Rho (fun v => if h : v ∈ J then z ⟨v, h⟩ else x ⟨v, h⟩)
              (fun v => if h : v ∈ J then z ⟨v, h⟩ else y ⟨v, h⟩)) =
            ∑ j, (p j : ℂ) * ∏ v, (σ j v).val (x v) (y v) := by
  intro J
  let V := {v : Fin 5 // v ∉ J}
  have hmem0 : r ∉ J := by
    simp only [J, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨by simp, by simp⟩
  have hmem1 : r + 1 ∉ J := by
    simp only [J, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fin5_add_ne r 1 2 (by decide), fin5_add_ne r 1 4 (by decide)⟩
  have hmem2 : r + 3 ∉ J := by
    simp only [J, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fin5_add_ne r 3 2 (by decide), fin5_add_ne r 3 4 (by decide)⟩
  let v0 : V := ⟨r, hmem0⟩
  let v1 : V := ⟨r + 1, hmem1⟩
  let v2 : V := ⟨r + 3, hmem2⟩
  have h01 : v0 ≠ v1 := fun h => fin5_add_ne r 0 1 (by decide) (by rw [add_zero]; exact congrArg Subtype.val h)
  have h02 : v0 ≠ v2 := fun h => fin5_add_ne r 0 3 (by decide) (by rw [add_zero]; exact congrArg Subtype.val h)
  have h12 : v1 ≠ v2 := fun h => fin5_add_ne r 1 3 (by decide) (congrArg Subtype.val h)
  have hVuniv : (Finset.univ : Finset V) = {v0, v1, v2} := by
    ext ⟨u, hu⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hne2 : u ≠ r + 2 := fun h => hu (by simp [J, h])
    have hne4 : u ≠ r + 4 := fun h => hu (by simp [J, h])
    have hd2 : u - r ≠ 2 := fun h => hne2 (sub_eq_iff_eq_add'.mp h)
    have hd4 : u - r ≠ 4 := fun h => hne4 (sub_eq_iff_eq_add'.mp h)
    have hcases : u - r = 0 ∨ u - r = 1 ∨ u - r = 3 := by
      generalize u - r = d at hd2 hd4 ⊢
      fin_cases d <;> simp_all
    rcases hcases with h | h | h
    · left; apply Subtype.ext; exact sub_eq_zero.mp h
    · right; left; apply Subtype.ext; exact sub_eq_iff_eq_add'.mp h
    · right; right; apply Subtype.ext; exact sub_eq_iff_eq_add'.mp h
  let σ : Fin 4 → V → {D : CStarMatrix Bool Bool ℂ // 0 ≤ D ∧ Matrix.trace D = 1} := fun j v =>
    if v = v0 then yPure (s0 j) else if v = v1 then yPure (s1 j) else xPure (s2 j)
  refine ⟨4, fun _ => (1 / 4 : ℝ), σ, fun _ => by norm_num, by norm_num, ?_⟩
  intro x y
  have hrhs : (∑ j : Fin 4, ((1 / 4 : ℝ) : ℂ) * ∏ v : V, (σ j v).val (x v) (y v)) =
      (8 : ℂ)⁻¹ * ((if x v0 = y v0 then 1 else 0) * (if x v1 = y v1 then 1 else 0) * (if x v2 = y v2 then 1 else 0) +
        (if x v0 = !y v0 then (if x v0 then Complex.I else -Complex.I) else 0) *
        (if x v1 = !y v1 then (if x v1 then Complex.I else -Complex.I) else 0) *
        (if x v2 = !y v2 then 1 else 0)) := by
    have hprod : ∀ j : Fin 4, ∏ v : V, (σ j v).val (x v) (y v) =
        (yPure (s0 j)).val (x v0) (y v0) * (yPure (s1 j)).val (x v1) (y v1) * (xPure (s2 j)).val (x v2) (y v2) := by
      intro j
      rw [hVuniv]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        h01, h02, h12, or_self, not_false_eq_true, σ, ite_true, ite_false, h01.symm, h02.symm, h12.symm]
      ring
    simp only [hprod, yPure_val, xPure_val]
    exact sum_four_pauli_mix _ _ _ _ _ _
  rw [hrhs]
  have h2J : r + 2 ∈ J := by simp [J]
  have h4J : r + 4 ∈ J := by simp [J]
  let j2 : J := ⟨r + 2, h2J⟩
  let j4 : J := ⟨r + 4, h4J⟩
  have h24 : j2 ≠ j4 := fun h => fin5_add_ne r 2 4 (by decide) (congrArg Subtype.val h)
  let eJ : (J → Bool) ≃ Bool × Bool :=
    { toFun := fun z => (z j2, z j4)
      invFun := fun p u => if u = j2 then p.1 else p.2
      left_inv := fun z => by
        funext ⟨u, hu⟩
        have hcases : u = r + 2 ∨ u = r + 4 := by simpa [J] using hu
        rcases hcases with rfl | rfl
        · simp [j2]
        · simp [j2, j4, h24.symm]
      right_inv := fun ⟨a, b⟩ => by simp [h24.symm] }
  rw [← Equiv.sum_comp eJ.symm]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hterm : ∀ b2 b4 : Bool,
      c5Rho (fun v => if h : v ∈ J then eJ.symm (b2, b4) ⟨v, h⟩ else x ⟨v, h⟩)
        (fun v => if h : v ∈ J then eJ.symm (b2, b4) ⟨v, h⟩ else y ⟨v, h⟩) =
        (32 : ℂ)⁻¹ *
          ((c5EdgeBit (x v0) (x v1) * c5EdgeBit (y v0) (y v1)) *
           (c5EdgeBit (x v1) b2 * c5EdgeBit b2 (x v2) * c5EdgeBit (y v1) b2 * c5EdgeBit b2 (y v2)) *
           (c5EdgeBit (x v2) b4 * c5EdgeBit b4 (x v0) * c5EdgeBit (y v2) b4 * c5EdgeBit b4 (y v0))) := by
    intro b2 b4
    let gx : Fin 5 → Bool := fun v => if h : v ∈ J then eJ.symm (b2, b4) ⟨v, h⟩ else x ⟨v, h⟩
    let gy : Fin 5 → Bool := fun v => if h : v ∈ J then eJ.symm (b2, b4) ⟨v, h⟩ else y ⟨v, h⟩
    have h0x : gx r = x v0 := by simp [gx, hmem0, v0]
    have h1x : gx (r + 1) = x v1 := by simp [gx, hmem1, v1]
    have h2x : gx (r + 2) = b2 := by simp [gx, h2J, eJ, j2]
    have h3x : gx (r + 3) = x v2 := by simp [gx, hmem2, v2]
    have h4x : gx (r + 4) = b4 := by simp [gx, h4J, eJ, j2, j4]
    have h0y : gy r = y v0 := by simp [gy, hmem0, v0]
    have h1y : gy (r + 1) = y v1 := by simp [gy, hmem1, v1]
    have h2y : gy (r + 2) = b2 := by simp [gy, h2J, eJ, j2]
    have h3y : gy (r + 3) = y v2 := by simp [gy, hmem2, v2]
    have h4y : gy (r + 4) = b4 := by simp [gy, h4J, eJ, j2, j4]
    show c5Rho gx gy = _
    rw [c5Rho_apply, c5Sign_shift r gx, c5Sign_shift r gy,
      h0x, h1x, h2x, h3x, h4x, h0y, h1y, h2y, h3y, h4y]
    ring
  simp only [hterm]
  generalize x v0 = a0; generalize x v1 = a1; generalize x v2 = a2
  generalize y v0 = b0; generalize y v1 = b1; generalize y v2 = b2
  cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    simp [c5EdgeBit, Complex.I_mul_I] <;> norm_num

private lemma c5_marginal_two_sep (J : Finset (Fin 5)) (hJ : J.card = 2) :
    ∃ (k : ℕ) (p : Fin k → ℝ)
      (σ : Fin k → {v : Fin 5 // v ∉ J} → {D : CStarMatrix Bool Bool ℂ // 0 ≤ D ∧ Matrix.trace D = 1}),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
        ∀ x y : {v : Fin 5 // v ∉ J} → Bool,
          (∑ z : J → Bool,
            c5Rho (fun v => if h : v ∈ J then z ⟨v, h⟩ else x ⟨v, h⟩)
              (fun v => if h : v ∈ J then z ⟨v, h⟩ else y ⟨v, h⟩)) =
            ∑ j, (p j : ℂ) * ∏ v, (σ j v).val (x v) (y v) := by
  rcases fin5_pair_classify J hJ with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact c5_marginal_adj_sep r
  · exact c5_marginal_nonadj_sep r

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply h
  exact ⟨c5Psi, c5Rho_trace, c5_not_sep, c5_marginal_one_not_sep, c5_marginal_two_sep⟩
