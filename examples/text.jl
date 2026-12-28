using Random

# String processing and number formatting and parsing, built from scalar arguments
# (indices into constant string tables), returning scalars, strings or tuples of
# them, so real Julia's result can be recorded and compared.
const WORDS = ("héllo, wörld", "a,b,,c", "", " spaced out ", "ΑΒΓ,δε", "x", "abcabcab",
    "Straße", "tab\tand\nnewline", "\xff\xfeinvalid", "12,345", "ǅemal")
const NEEDLES = ("", "a", "ab", "c,", "ö", ",", "zz", "ß", "\n", "bca")
const NUMSTRS = ("42", "-17", "+5", " 12 ", "0x1f", "0b101", "9223372036854775807",
    "9223372036854775808", "-9223372036854775808", "1_000", "", "12a", "٣", "1e3")
const FLOATSTRS = ("1.5", "-0.0", "1e308", "1e309", "NaN", "-Inf", "0x1p-3", "2.5e-324",
    " 3.25 ", "1.", ".5", "1.0e", "inf", "1_0.0")

fltstr(x::Float64) = string(x)
f32str(x::Float32) = string(x)
fltround(x::Float64) = parse(Float64, string(x)) === x
fltparse(i::Int8) = tryparse(Float64, FLOATSTRS[i])
sciparse(m::Int, e::Int16) = tryparse(Float64, string(m, "e", e))
hexparse(m::Int, e::Int16) = tryparse(Float64, string("0x", string(m; base=16), "p", e))
intparse(i::Int8) = tryparse(Int, NUMSTRS[i])
basestr(x::Int, base::Int8, pad::Int8) = string(x; base=Int(base), pad=Int(pad))
bitstr(x::Int16) = bitstring(x)
padstr(x::Int, n::Int8) = (lpad(string(x), n, '0'), rpad(string(x), n))
interp(x::Int, y::Float64) = "x=$x, y=$y"
splitjoin(i::Int8) = join(reverse(split(WORDS[i], ',')), ';')
replacestr(i::Int8, j::Int8) = replace(WORDS[i], NEEDLES[j] => "<>")
casemap(i::Int8) = (uppercase(WORDS[i]), lowercase(WORDS[i]), titlecase(WORDS[i]))
locate(i::Int8, j::Int8) = (occursin(NEEDLES[j], WORDS[i]), findfirst(NEEDLES[j], WORDS[i]),
    findlast(NEEDLES[j], WORDS[i]), count(NEEDLES[j], WORDS[i]))
measure(i::Int8) = (s = WORDS[i]; (length(s), ncodeunits(s), isvalid(s), textwidth(s)))
graphemes(i::Int8) = (gs = collect(Base.Unicode.graphemes(WORDS[i])); (length(gs), isempty(gs) ? "" : String(last(gs))))
trimmed(i::Int8) = (s = WORDS[i]; (reverse(s), strip(s), chop(s), first(s, 3), last(s, 2)))
# Unicode properties of the 32 codepoints from `start`, summed.
ucblock(start::Int32) = (cs = Char.(start:start+Int32(31));
    (sum(Base.Unicode.category_code, cs), sum(Int, uppercase.(cs)), sum(Int, lowercase.(cs)),
     sum(Int, titlecase.(cs)), sum(textwidth, cs)))
charinfo(c::Char) = (isletter(c), isdigit(c), isspace(c), uppercase(c), codepoint(c), ncodeunits(c))
crcword(x::UInt128, seed::UInt32) = Base._crc32c(x, seed)
crctext(i::Int8, seed::UInt32) = Base._crc32c(WORDS[i], seed)
crcarray(x::Int64, seed::UInt32) = Base._crc32c(collect(reinterpret(UInt8, [x, x + 1, x - 1])), seed)
crctuple(x::Int32, seed::UInt32) = Base._crc32c((x % UInt8, (x >> 8) % UInt8, (x >> 16) % UInt8, (x >> 24) % UInt8), seed)

const J2L_ENTRIES = [
    Tuple{typeof(fltstr), Float64}, Tuple{typeof(f32str), Float32}, Tuple{typeof(fltround), Float64},
    Tuple{typeof(fltparse), Int8}, Tuple{typeof(intparse), Int8},
    Tuple{typeof(sciparse), Int, Int16}, Tuple{typeof(hexparse), Int, Int16},
    Tuple{typeof(basestr), Int, Int8, Int8}, Tuple{typeof(bitstr), Int16},
    Tuple{typeof(padstr), Int, Int8}, Tuple{typeof(interp), Int, Float64},
    Tuple{typeof(splitjoin), Int8}, Tuple{typeof(replacestr), Int8, Int8},
    Tuple{typeof(casemap), Int8}, Tuple{typeof(locate), Int8, Int8},
    Tuple{typeof(measure), Int8}, Tuple{typeof(graphemes), Int8}, Tuple{typeof(trimmed), Int8}, Tuple{typeof(charinfo), Char},
    Tuple{typeof(ucblock), Int32},
    Tuple{typeof(crcword), UInt128, UInt32}, Tuple{typeof(crctext), Int8, UInt32},
    Tuple{typeof(crcarray), Int64, UInt32}, Tuple{typeof(crctuple), Int32, UInt32},
]

const FLOATPOOL = (0.0, -0.0, 1.0, 0.1, 1/3, 1e16, 1.5e-7, 123456.789, 5e-324, floatmax(Float64),
    Inf, -Inf, NaN, 2.0^53, 1e21, 9.999999999999999e22)
const CHARS = ('a', 'Z', '7', ' ', 'ß', 'ǅ', 'Ω', '٣', '\t', '😀', '\0', '\U10ffff')

const J2L_CALLS = Tuple{String, Any, Tuple}[]
let rng = Random.Xoshiro(20261105)
    flt() = rand(rng) < 0.5 ? randn(rng) * 10.0^rand(rng, -30:30) : rand(rng, FLOATPOOL)
    for i in 1:60
        push!(J2L_CALLS, ("fltstr $i", fltstr, (flt(),)))
        push!(J2L_CALLS, ("f32str $i", f32str, (Float32(flt()),)))
        push!(J2L_CALLS, ("fltround $i", fltround, (flt(),)))
        push!(J2L_CALLS, ("basestr $i", basestr, (rand(rng, (rand(rng, Int), rand(rng, -40:40), typemin(Int))),
            rand(rng, (Int8(2), Int8(8), Int8(10), Int8(16), Int8(36), Int8(-2), Int8(1))), rand(rng, Int8(0):Int8(20)))))
        push!(J2L_CALLS, ("bitstr $i", bitstr, (rand(rng, Int16),)))
        push!(J2L_CALLS, ("padstr $i", padstr, (rand(rng, -999:999), rand(rng, Int8(-1):Int8(8)))))
        push!(J2L_CALLS, ("interp $i", interp, (rand(rng, -99:99), flt())))
        push!(J2L_CALLS, ("charinfo $i", charinfo, (rand(rng, CHARS),)))
        push!(J2L_CALLS, ("sciparse $i", sciparse, (rand(rng, (rand(rng, Int), rand(rng, 1:99), 2^53 + 1, 9007199254740993, 17976931348623157)),
            rand(rng, (rand(rng, Int16(-360):Int16(330)), Int16(-324), Int16(-308), Int16(292), Int16(308))))))
        push!(J2L_CALLS, ("hexparse $i", hexparse, (rand(rng, (rand(rng, Int), rand(rng, 0:99), 2^53 + 1)),
            rand(rng, (rand(rng, Int16(-1140):Int16(1030)), Int16(-1074), Int16(-1137), Int16(960))))))
    end
    for (i, start) in enumerate([0x0, 0x80, 0x100, 0x370, 0x1e00, 0x1f00, 0x2c00, 0xa640, 0xab70, 0xd7f0,
            0xff00, 0x10400, 0x1e900, 0x1f1e0, 0x10ffe0, rand(rng, 0:0x10ffe0, 45)...])
        push!(J2L_CALLS, ("ucblock $i", ucblock, (Int32(start),)))
    end
    for i in 1:length(FLOATSTRS)
        push!(J2L_CALLS, ("fltparse $i", fltparse, (Int8(i),)))
    end
    for i in 1:length(NUMSTRS)
        push!(J2L_CALLS, ("intparse $i", intparse, (Int8(i),)))
    end
    for i in 1:length(WORDS)
        push!(J2L_CALLS, ("splitjoin $i", splitjoin, (Int8(i),)))
        push!(J2L_CALLS, ("casemap $i", casemap, (Int8(i),)))
        push!(J2L_CALLS, ("measure $i", measure, (Int8(i),)))
        push!(J2L_CALLS, ("graphemes $i", graphemes, (Int8(i),)))
        push!(J2L_CALLS, ("trimmed $i", trimmed, (Int8(i),)))
        for j in 1:length(NEEDLES)
            push!(J2L_CALLS, ("replacestr $i $j", replacestr, (Int8(i), Int8(j))))
            push!(J2L_CALLS, ("locate $i $j", locate, (Int8(i), Int8(j))))
        end
    end
    for i in 1:20
        seed = rand(rng, UInt32)
        push!(J2L_CALLS, ("crcword $i", crcword, (rand(rng, UInt128), seed)))
        push!(J2L_CALLS, ("crctext $i", crctext, (rand(rng, Int8(1):Int8(length(WORDS))), seed)))
        push!(J2L_CALLS, ("crcarray $i", crcarray, (rand(rng, Int64), seed)))
        push!(J2L_CALLS, ("crctuple $i", crctuple, (rand(rng, Int32), seed)))
    end
end
