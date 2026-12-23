import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega
import Teorema1395Filtro5SC10

namespace MILO.Teorema1395Verificado

private theorem periodo_aux {R : Type*} [Monoid R] (u : R) (n m : ℕ) (hm : u ^ m = 1) :
    u ^ n = u ^ (n % m) := by
  calc
    u ^ n = u ^ (m * (n / m) + n % m) := congrArg (u ^ ·) (by have := Nat.mod_add_div n m; omega)
    _ = _ := by rw [pow_add, pow_mul, hm, one_pow, one_mul]

/-- Motor 1: Generalización universal del Teorema #1395 para cualquier terna (p, q, r)
    con p ≡ 3 (mod 5), q² ≡ 4 (mod 5) y r ≢ 0 (mod 5). -/
theorem generalizacion_filtro5_universal (x p q r : ℤ) (h b c : ℕ)
    (hh : h % 2 = 1)
    (hp : (p : ZMod 5) = 3)
    (hq : (q : ZMod 5) ^ 2 = 4)
    (hr : (r : ZMod 5) ≠ 0)
    (eqn : x ^ 2 + r ^ (4 * c) = p ^ h * q ^ (2 * b)) :
    (h + 2 * b) % 4 = 3 := by
  have H := congrArg (Int.castRingHom (ZMod 5)) eqn
  simp only [map_add, map_mul, map_pow, Int.coe_castRingHom] at H
  have hr4 : (r : ZMod 5) ^ 4 = 1 :=
    (by decide : ∀ z : ZMod 5, z ≠ 0 → z ^ 4 = 1) (r : ZMod 5) hr
  rw [hp, pow_mul (r : ZMod 5), hr4, one_pow, pow_mul (q : ZMod 5), hq,
      periodo_aux (3 : ZMod 5) h 4 (by decide),
      periodo_aux (4 : ZMod 5) b 2 (by decide)] at H
  have tab := (by decide : ∀ (z : ZMod 5) (j : Fin 4) (k : Fin 2),
    j.val % 2 = 1 → z ^ 2 + 1 = (3 : ZMod 5) ^ j.val * (4 : ZMod 5) ^ k.val →
      (j.val + 2 * k.val) % 4 = 3)
    (x : ZMod 5) ⟨h % 4, by omega⟩ ⟨b % 2, by omega⟩ (by change h % 4 % 2 = 1; omega) H
  change (h % 4 + 2 * (b % 2)) % 4 = 3 at tab
  omega

/-- Motor 2: Clasificación exacta de residuos cuadráticos módulo 5 y restricción forzada
    sobre la raíz x: x² + 1 nunca es 3 ni 4 (mod 5), y la ecuación obliga a x ≡ ±1 (mod 5). -/
theorem clasificacion_residuos_mod5_1395 (x : ℤ) (h b c : ℕ)
    (hh : h % 2 = 1)
    (eqn : x ^ 2 + 181 ^ (4 * c) = (13 : ℤ) ^ h * 17 ^ (2 * b)) :
    (∀ z : ZMod 5, z ^ 2 + 1 ≠ 3 ∧ z ^ 2 + 1 ≠ 4) ∧
    ((x : ZMod 5) = 1 ∨ (x : ZMod 5) = 4) := by
  refine ⟨by decide, ?_⟩
  have hmod := MILO.SC10Mod5y7.filtro5 x h b c hh eqn
  have H := congrArg (Int.castRingHom (ZMod 5)) eqn
  simp only [map_add, map_mul, map_pow, Int.coe_castRingHom] at H
  change (x : ZMod 5) ^ 2 + (181 : ZMod 5) ^ (4 * c) = (13 : ZMod 5) ^ h * 17 ^ (2 * b) at H
  rw [show (181 : ZMod 5) = 1 by decide, one_pow, pow_mul (17 : ZMod 5),
      periodo_aux (13 : ZMod 5) h 4 (by decide),
      periodo_aux ((17 : ZMod 5) ^ 2) b 2 (by decide)] at H
  have htab := (by decide : ∀ (z : ZMod 5) (j : Fin 4) (k : Fin 2),
    (j.val + 2 * k.val) % 4 = 3 → z ^ 2 + 1 = (13 : ZMod 5) ^ j.val * ((17 : ZMod 5) ^ 2) ^ k.val →
      z = 1 ∨ z = 4)
    (x : ZMod 5) ⟨h % 4, by omega⟩ ⟨b % 2, by omega⟩ (by change (h % 4 + 2 * (b % 2)) % 4 = 3; omega) H
  exact htab

/-- Motor 3: Puente algebraico hacia el cruce módulo 324 en SC10 (Sección 8.108):
    combinando #1395 con la restricción previa h ≡ 9 ó 63 (mod 162) se eliminan la mitad
    de las clases módulo 324 según la paridad de b. -/
theorem puente_cruce324_SC10_1395 (x : ℤ) (h b c : ℕ)
    (hh : h % 2 = 1)
    (hprev : h % 162 = 9 ∨ h % 162 = 63)
    (eqn : x ^ 2 + 181 ^ (4 * c) = (13 : ℤ) ^ h * 17 ^ (2 * b)) :
    (b % 2 = 1 ∧ (h % 324 = 9 ∨ h % 324 = 225)) ∨
    (b % 2 = 0 ∧ (h % 324 = 171 ∨ h % 324 = 63)) := by
  have hmod := MILO.SC10Mod5y7.filtro5 x h b c hh eqn
  omega

/-- Motor 4: Realizabilidad local módulo 5 en ambas ramas de (h + 2b) ≡ 3 (mod 4)
    y contraste con la obstrucción en (h + 2b) ≡ 1 (mod 4). -/
theorem realizabilidad_local_mod5_1395 :
    ((1 : ZMod 5) ^ 2 + (181 : ZMod 5) ^ (4 * 1) = (13 : ZMod 5) ^ 3 * (17 : ZMod 5) ^ (2 * 0)) ∧
    ((1 : ZMod 5) ^ 2 + (181 : ZMod 5) ^ (4 * 1) = (13 : ZMod 5) ^ 1 * (17 : ZMod 5) ^ (2 * 1)) ∧
    (∀ z : ZMod 5, z ^ 2 + (181 : ZMod 5) ^ 4 ≠ (13 : ZMod 5) ^ 1 * (17 : ZMod 5) ^ 0) ∧
    (∀ z : ZMod 5, z ^ 2 + (181 : ZMod 5) ^ 4 ≠ (13 : ZMod 5) ^ 3 * (17 : ZMod 5) ^ 2) := by
  decide

/-- Motor 5: Necesidad independiente de las hipótesis del Teorema #1395 y su generalización:
    (a) sin h impar existe solución entera exacta con (h + 2b) % 4 = 0 ≠ 3;
    (b) sin p ≡ 3 (mod 5) (p = 17 ≡ 2) hay solución mod 5 con (h + 2b) % 4 = 1 ≠ 3;
    (c) sin r ≢ 0 (mod 5) (r = 5) hay solución mod 5 con (h + 2b) % 4 = 1 ≠ 3. -/
theorem necesidad_hipotesis_teorema_1395 :
    ((0 : ℤ) ^ 2 + 181 ^ (4 * 0) = (13 : ℤ) ^ 0 * 17 ^ (2 * 0) ∧ (0 + 2 * 0) % 4 ≠ 3) ∧
    ((1 : ZMod 5) ^ 2 + (181 : ZMod 5) ^ 4 = (17 : ZMod 5) ^ 1 * (17 : ZMod 5) ^ 0 ∧ (1 + 2 * 0) % 4 ≠ 3) ∧
    ((0 : ZMod 5) ^ 2 + (5 : ZMod 5) ^ 4 = 0 ∧ (3 : ZMod 5) ^ 1 * (4 : ZMod 5) ^ 0 = 3) := by
  decide

/-- Teorema Maestro del paquete #1395: integra el Teorema #1395 oficial (`filtro5`) con su
    generalización universal mod 5, la restricción de la raíz x ≡ ±1 (mod 5), el puente al
    cruce módulo 324 en SC10, la realizabilidad local y la necesidad de hipótesis. -/
theorem teorema_1395_maestro :
    (∀ (x : ℤ) (h b c : ℕ), h % 2 = 1 →
      x ^ 2 + 181 ^ (4 * c) = (13 : ℤ) ^ h * 17 ^ (2 * b) →
      (h + 2 * b) % 4 = 3 ∧ ((x : ZMod 5) = 1 ∨ (x : ZMod 5) = 4)) ∧
    (∀ (x p q r : ℤ) (h b c : ℕ), h % 2 = 1 →
      (p : ZMod 5) = 3 → (q : ZMod 5) ^ 2 = 4 → (r : ZMod 5) ≠ 0 →
      x ^ 2 + r ^ (4 * c) = p ^ h * q ^ (2 * b) → (h + 2 * b) % 4 = 3) ∧
    (∀ (x : ℤ) (h b c : ℕ), h % 2 = 1 → (h % 162 = 9 ∨ h % 162 = 63) →
      x ^ 2 + 181 ^ (4 * c) = (13 : ℤ) ^ h * 17 ^ (2 * b) →
      (b % 2 = 1 ∧ (h % 324 = 9 ∨ h % 324 = 225)) ∨
      (b % 2 = 0 ∧ (h % 324 = 171 ∨ h % 324 = 63))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x h b c hh eqn
    exact ⟨MILO.SC10Mod5y7.filtro5 x h b c hh eqn, (clasificacion_residuos_mod5_1395 x h b c hh eqn).2⟩
  · intro x p q r h b c hh hp hq hr eqn
    exact generalizacion_filtro5_universal x p q r h b c hh hp hq hr eqn
  · intro x h b c hh hprev eqn
    exact puente_cruce324_SC10_1395 x h b c hh hprev eqn

#print axioms MILO.SC10Mod5y7.filtro5
#print axioms generalizacion_filtro5_universal
#print axioms clasificacion_residuos_mod5_1395
#print axioms puente_cruce324_SC10_1395
#print axioms realizabilidad_local_mod5_1395
#print axioms necesidad_hipotesis_teorema_1395
#print axioms teorema_1395_maestro

end MILO.Teorema1395Verificado
