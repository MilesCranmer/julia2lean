include("../../../translator/import.jl")
include("functions.jl")

function compare(f, args...)
    result, nanoseconds = J2LImport.outcome(f, args)
    arguments = [join(J2LImport.tokens(typeof(x), x), ",") for x in args]
    file = tempname(pwd()) * ".json"
    write(file, J2LImport.json([(; arguments, result, nanoseconds)]))
    println("julia_compare $f \"$(basename(file))\"")
end

println("import Functions")
for s in ("", "é世", "unseen αxab", "a\0a", "abacd")
    for f in (head_char, char_count, count_a, count_chars, has_x, begins_ab, ends_ab, greet, slice_text)
        compare(f, s)
    end
    for i in (0, 1, ncodeunits(s), ncodeunits(s) + 1)
        compare(byte_at, s, i)
    end
    for prefix in ("", "é", "ab", "a\0", s)
        compare(begins, s, prefix)
    end
    for f in (concat_text, string_text), t in ("", "β")
        compare(f, s, t)
    end
end
