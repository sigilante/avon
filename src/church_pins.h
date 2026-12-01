/*  The Church numeral operations' pinned terms and CSUC, printed by
 *  lean/Church.lean, which proves each operation computes its function
 *  on every input (AvonChurch.add_spec .. sub_spec), a held numeral a
 *  numeral (held_rep), the unfold a reduct (unfold_steps) and its model
 *  of church_fire sound (fire_sound).  Generated; do not edit. */

#define AV_PIN_CSUC \
    "S (S (K S) K)"

#define AV_PIN_CADD \
    "S (K S) (S (K (S (K S))) (S (K K)))"

#define AV_PIN_CMUL \
    "S (K S) K"

#define AV_PIN_CEXP \
    "S (K (S I)) K"

#define AV_PIN_CPRED \
    "S (S (K S) (S (K (S (K S))) (S (S (K S) (S (K (S (K S))) (S (K (S (K K))" \
    ") (S (S (K S) K) (K (S (K (S (K (S I)))) (S (K (S (K K))) (S (K (S I)) K" \
    ")))))))) (K (K K))))) (K (K (K I)))"

#define AV_PIN_CSUB \
    "S (K (S (S I (K (S (S (K S) (S (K (S (K S))) (S (S (K S) (S (K (S (K S))" \
    ") (S (K (S (K K))) (S (S (K S) K) (K (S (K (S (K (S I)))) (S (K (S (K K)" \
    ")) (S (K (S I)) K)))))))) (K (K K))))) (K (K (K I)))))))) K"

