# Recuento de conjuntos independientes y números de Ramsey multicolores

**Bernardo Quintero** · 19 de diciembre de 2026 · [Correo](mailto:bernardo.quintero@gmail.com) · [English](README.md)

[Artículo con suplemento](ramsey-with-supplement.pdf) · [Artículo](ramsey.pdf) · [Fuente del artículo](ramsey.tex) · [Guía de las pruebas](supplement.pdf) · [Fuente de la guía](supplement.tex) · [Enunciados de Lean](validation/report/statements.txt) · [Verificación externa](validation/README.md)

## Qué demuestra el artículo

Para $s\ge2$ y $t>(s-1)!$ fijos se obtiene el orden exacto

$$
r(K_{s,t},K_{s,t},K_n)=\Theta_{s,t}((n/\log n)^s).
$$

También se determina el orden cuando los dos grafos prohibidos son copias de $C_4$, $C_6$ o $C_{10}$. Para un único $C_4$ frente a una clique se demuestra la cota inferior $\Omega(n^{3/2}/\sqrt{\log n})$. En este último problema el orden sigue abierto.

La herramienta principal es un teorema de recuento bajo hipótesis de varianza y de vecindades comunes. Adaptamos el método de Shangguan mediante un estadístico con signo en muestras de tamaño fijo. Dos formulaciones de la pregunta espectral de Verstraëte reciben una respuesta negativa. El teorema 6 determina la constante crítica para cada densidad límite $p=1-1/s$ con $s$ potencia de primo, con valor $p/(8\log s)$ y divergencia posible en la igualdad. Siguen abiertas la constante universal óptima y la pregunta puramente espectral a densidades polinómicamente pequeñas.

## Qué cubre Lean

* [Teoremas 1 y 2 para el ciclo de longitud cuatro](lean/Ramsey/Four.lean), con ambas cotas para dos colores prohibidos y la cota inferior para uno.
* [Teorema 4](lean/Ramsey/MainCount.lean), con todos los cuantificadores y una constante explícita en el resultado.
* [Teorema 5](lean/Ramsey/Obstruction.lean), incluidas las dos formulaciones y la [familia de densidad decreciente](lean/Ramsey/Thin.lean).
* [Teorema 6](lean/Ramsey/Sufficiency.lean), incluida la [cota con parámetro libre](lean/Ramsey/Gaussian.lean) y el [umbral exacto en las densidades indicadas](lean/Ramsey/Sharp.lean).
* [Proposición 7](lean/Ramsey/Finite.lean), [corolario 8](lean/Ramsey/Profile.lean) con [igualdad asintótica](lean/Ramsey/DenseProfile.lean) y [lema 12](lean/Ramsey/Short.lean).

El código usa variantes de los lemas 9 a 11. En particular, [`Ramsey.exceptional`](lean/Ramsey/Exceptional.lean) permite a lo sumo $u/1000$ vértices excepcionales. Esta cota fija basta para demostrar el teorema 4 completo. El lema 10 del artículo obtiene la cota más fuerte $o(u)$.

Los siguientes argumentos se desarrollan solo en el artículo.

* Los casos restantes de los teoremas 1 y 2, incluida la familia general de grafos bipartitos completos más allá de $C_4$, la aplicación a $K_{3,3}$ y los ciclos $C_6$ y $C_{10}$. También el teorema 3 y su extensión de «Unrestricted parameters».
* La monotonía respecto al tamaño del conjunto, las variantes de la pregunta 16 con redondeo hacia abajo o al entero más cercano (Lean redondea hacia arriba) y las aplicaciones positivas del teorema 4 en la sección 1.2, incluidos los grafos de polaridad y de normas.
* La igualdad en las cotas espectrales de los ejemplos de los teoremas 5 y 6, el ejemplo adicional en que $(d/M)\log M$ diverge arbitrariamente despacio y el argumento de «Changing both logarithms».
* La comparación con Alon–Rödl, las cotas uniformes (5) y (6), el recuento asintótico mediante subespacios totalmente isótropos maximales y la discusión «A finer transition» de la sección 3.

La [guía](supplement.pdf) explica los predicados que se usan para $C_4$ y su interpretación en términos de coloraciones. Para revisar los enunciados, se puede empezar por las [declaraciones impresas](validation/report/statements.txt) que genera [`Statements.lean`](lean/Statements.lean). Para `cover_lemma` hay que consultar también las nueve definiciones auxiliares de la página 3 de la guía. Son [`Bounds`](lean/Ramsey/Model.lean), [`Controls`](lean/Ramsey/Parameters.lean), [`HasCovers`](lean/Ramsey/Counting.lean), [`margin`](lean/Ramsey/Setup.lean), [`votes`](lean/Ramsey/Slack.lean) y los costes de las clases [típica](lean/Ramsey/Typical.lean) y [atípica](lean/Ramsey/Atypical.lean), de [fila](lean/Ramsey/RowSum.lean) y de [cobertura](lean/Ramsey/Covering.lean).

## Cómo comprobar el paquete

Desde el directorio descomprimido, con Bash, GNU coreutils y Python 3.10 o posterior, se pueden ejecutar estos comandos. En macOS se puede sustituir la línea de `sha256sum` por `shasum -a 256 -c SHA256SUMS`.

~~~bash
set -eo pipefail
sha256sum -c SHA256SUMS
python3 -B -O verify28.py | cmp verify28.log -
~~~

El [inventario](SHA256SUMS) cubre todos los ficheros distribuidos salvo el propio inventario, incluida la configuración de Git y de integración continua. El [verificador de Python](verify28.py) solo necesita la biblioteca estándar. Comprueba casos finitos de la proposición 7, las construcciones simplécticas y sus levantamientos, grafos de normas pequeños y covarianzas con signo. La [salida esperada](verify28.log) indica los rangos.

La [integración continua](.github/workflows/verify.yml) comprueba además la lista de resultados, la huella de la exportación descomprimida y la presencia de las pruebas de todos los resultados de la lista. Estas comprobaciones se ejecutan sin compilar Lean. La opción `rebuild_lean` de la ejecución manual permite compilar las fuentes y repetir la comprobación con el núcleo.

## Cómo comprobar las pruebas desde las fuentes

Con Elan instalado, se pueden ejecutar los siguientes comandos desde la raíz del paquete. El proyecto fija Lean 4.34.1 y la versión de Mathlib. La primera ejecución descarga las dependencias.

~~~bash
set -eo pipefail
cd lean
lake exe cache get
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Checks.lean
lake env lean -DautoImplicit=false -DwarningAsError=true Statements.lean | cmp ../validation/report/statements.txt -
~~~

Los [206 resultados](validation/targets.txt) incluyen lemas auxiliares. Sus pruebas usan únicamente `propext`, `Classical.choice` y `Quot.sound`. Las [instrucciones y los registros de validación](validation/README.md) documentan la comprobación con el núcleo, la regeneración de la exportación incluida y su verificación mediante con-ron, con-leche y Nanoda. Cada verificador aceptó un control válido y lo rechazó tras sustituir una prueba por su tipo.

## Cómo reproducir los PDF

Tras ejecutar `export SOURCE_DATE_EPOCH=1797638400`, hay que ejecutar tres veces cada uno de los comandos `pdflatex -halt-on-error ramsey.tex` y `pdflatex -halt-on-error supplement.tex`. La reproducción byte a byte depende de la distribución de TeX y de las fuentes tipográficas. Para combinar los dos PDF con marcadores, enlaces y numeración independiente, se usa `python3 combine.py` con `pypdf==7.4.1`.

[Licencia Apache 2.0](LICENSE) · Copyright 2026 Bernardo Quintero

AI contribuyó sustancialmente a descubrir y comprobar las demostraciones, a la formalización en Lean, a la revisión bibliográfica y a la redacción del artículo.
