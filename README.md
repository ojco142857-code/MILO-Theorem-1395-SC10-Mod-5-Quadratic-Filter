# Teorema #1395 de MILO — Filtro cuadrático módulo 5 en SC10 (`filtro5`)

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia ([cuadradosmagicos3x3.com](https://cuadradosmagicos3x3.com/))  
**Fuente en MILO / MILO source:** `FORMAL_N3/SC10Mod5y7_8_108.lean` (líneas 26–37, Sección 8.108)  
**Verificación formal / Formal verification:** Lean 4.36.0 + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar `[propext, Classical.choice, Quot.sound]` / `[propext, Quot.sound]`) + SymPy 1.14.0 (`ALL_OK`).

---

## Español — Enunciado y alcance

Dentro del programa MILO sobre el problema del cuadrado mágico $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, nueve entradas distintas y primitivas, ocho sumas mágicas iguales), el **Teorema #1395 (`filtro5`, Sección 8.108)** establece una obstrucción cuadrática exacta módulo $5$ en la ecuación diofántica exponencial de la configuración simplemente central **SC10** ($c_{\mathrm{par}} = 1$ en Nivel 3, $N_3$):

> **Teorema #1395 (`MILO.SC10Mod5y7.filtro5`).** Para todo $x \in \mathbb{Z}$ y $h, b, c \in \mathbb{N}$ con $h \equiv 1 \pmod 2$, si
> $$x^2 + 181^{4c} = 13^h \cdot 17^{2b},$$
> entonces necesariamente $(h + 2b) \equiv 3 \pmod 4$.

### Motores estructurales certificados en este paquete

1. **`generalizacion_filtro5_universal`:** generaliza `#1395` a toda terna entera $(p, q, r)$ con $p \equiv 3 \pmod 5$, $q^2 \equiv 4 \pmod 5$ y $r \not\equiv 0 \pmod 5$.
2. **`clasificacion_residuos_mod5_1395`:** demuestra que $z^2 + 1 \not\equiv 3, 4 \pmod 5$ para todo $z$ y que toda solución de la ecuación obliga a $x \equiv \pm 1 \pmod 5$ ($5 \nmid x$).
3. **`puente_cruce324_SC10_1395`:** acopla `#1395` con la restricción previa $h \equiv 9 \text{ ó } 63 \pmod{162}$ (Sección 8.107), eliminando la mitad de las clases módulo $324$ ($b$ impar $\Rightarrow h \equiv 9, 225 \pmod{324}$; $b$ par $\Rightarrow h \equiv 63, 171 \pmod{324}$).
4. **`realizabilidad_local_mod5_1395`:** acredita con testigos exactos en $\mathbb{Z}/5\mathbb{Z}$ que ambas ramas de $(h + 2b) \equiv 3 \pmod 4$ son localmente realizables, mientras que $(h + 2b) \equiv 1 \pmod 4$ es imposible.
5. **`necesidad_hipotesis_teorema_1395`:** demuestra con contraejemplos explícitos (incluyendo $0^2 + 181^0 = 13^0 \cdot 17^0$ en $\mathbb{Z}$) la necesidad independiente de cada hipótesis.
6. **`teorema_1395_maestro`:** unifica `#1395` con sus motores estructurales.

**Delimitación honesta:** este teorema cierra la mitad de las clases módulo $4$ y módulo $324$ de los exponentes $(h, b)$ en la ecuación de SC10; no cierra por sí solo la totalidad de SC10, ni el cierre global de $N_3$, ni el problema $9/9$ estrictamente positivo para $\omega(E) \ge 4$.

---

## English — Statement and Scope

Within the MILO research program on the $3 \times 3$ magic square of nine strictly positive distinct primitive perfect squares ($+z^2 > 0$, eight equal magic sums), **Theorem #1395 (`filtro5`, Section 8.108)** establishes an exact quadratic obstruction modulo $5$ for the exponential Diophantine equation arising in the simply central configuration **SC10** ($c_{\mathrm{par}} = 1$ in Level 3, $N_3$):

> **Theorem #1395 (`MILO.SC10Mod5y7.filtro5`).** For all $x \in \mathbb{Z}$ and $h, b, c \in \mathbb{N}$ with $h \equiv 1 \pmod 2$, if
> $$x^2 + 181^{4c} = 13^h \cdot 17^{2b},$$
> then necessarily $(h + 2b) \equiv 3 \pmod 4$.

In addition to the pure extract (`Teorema1395Filtro5SC10.lean`), the Lake target `Teorema1395Filtro5SC10Verificado.lean` certifies five structural extensions: universal generalization to all $(p, q, r)$ with $p \equiv 3 \pmod 5$, $q^2 \equiv 4 \pmod 5$, $r \not\equiv 0 \pmod 5$; forced root congruence $x \equiv \pm 1 \pmod 5$; exact bridge to the modulo-$324$ filter in SC10; local realizability witnesses modulo $5$; and independence/necessity counterexamples for every hypothesis.

**Honest scope:** this result unconditionally rules out half of the modulo-$4$ and modulo-$324$ exponent classes in SC10; it does not by itself close SC10, Level 3 ($N_3$), or the general $9/9$ problem for $\omega(E) \ge 4$.

---

## Contenido del paquete / Package Contents (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_1395.pdf` / `Articulo_Cientifico_Teorema_1395.tex`
2. `Demostracion_Completa_Teorema_1395.pdf` / `Demostracion_Completa_Teorema_1395.tex`
3. `README.md`
4. `Teorema1395Filtro5SC10.lean`
5. `Teorema1395Filtro5SC10Verificado.lean`
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`
9. `lake-manifest.json`
10. `lean-toolchain`
