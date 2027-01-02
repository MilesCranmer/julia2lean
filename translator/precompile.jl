# While Julia stores the package `J2LImport`, import small methods once, so that it stores the compiled code of every part.

module Examples end

if ccall(:jl_generating_output, Cint, ()) == 1
    let project = Base.ACTIVE_PROJECT[],
        state = [getglobal(m, n) for m in (@__MODULE__, J2LTranslator) for n in names(m; all=true) if isdefined(m, n)],
        text = """
            struct Sides{T}; w::T; h::T; end
            area(s::Sides{Int}) = s.w * s.h
            wide(x::Float64) = Sides(x, 2x)
            half(x::Int) = iseven(x) ? x ÷ 2 : nothing
            pick(a::Int, i::Int) = [a, 2][i]
            scale(x::Int; by=2) = x * by
            twice(x) = x + x
            const ORIGIN = Sides(0, 1)
            const SIZES = [1, 2]
            const NAMES = Dict(:a => 1)
            mutable struct Link; value::Int; next::Union{Nothing,Link}; end
            links(l::Union{Nothing,Link}) = l === nothing ? 0 : 1 + links(l.next)
            link(l::Union{Nothing,Link}, x::Int) = Link(x, l)
            struct Slot{T}; empty::Bool; x::T; end
            mutable struct Twig
                degree::UInt8
                value::Float64
                parts::Tuple{Slot{Twig},Slot{Twig}}
                Twig(x::Float64) = (t = new(0x00, x); t.parts = (Slot(true, t), Slot(true, t)); t)
                Twig(x::Float64, a::Twig) = (t = new(0x01, x); t.parts = (Slot(false, a), Slot(true, t)); t)
                Twig(x::Float64, a::Twig, b::Twig) = new(0x02, x, (Slot(false, a), Slot(false, b)))
            end
            first_value(t::Twig) = t.degree == 0x00 ? t.value : first_value(t.parts[1].x)
            """

        tables = filter(x -> x isa Union{AbstractDict, AbstractSet, AbstractVector} && isempty(x), state)
        values = [x => x[] for x in state if x isa Ref && isassigned(x)]
        Base.ACTIVE_PROJECT[] = joinpath(Sys.STDLIB, "Project.toml")
        mktempdir() do dir
            file = joinpath(dir, "examples.jl")
            source = (; file, original=file, syntax=Meta.parseall(text; filename=file))
            checkinputs(source.syntax, file)
            Base.include_string(Examples, text, file)
            SOURCE[] = (; file, original=file)
            # An import observes the constructors in a process of its own, which needs this package.
            Base.invokelatest() do
                OBSERVED[Examples.Twig] = variantsof(Examples.Twig, observe(Examples.Twig))
            end
            methods = Base.invokelatest(filemethods, file)
            Base.invokelatest(define_keyword_methods, methods, file)
            Base.invokelatest(define_callable_methods, methods, file)
            Base.invokelatest(translate, source, dir, "Example")
            Base.invokelatest() do
                for (f, types) in ((Examples.area, Any[Examples.Sides{Int}]), (Examples.half, Any[Int]),
                                   (Examples.pick, Any[Int, Int]), (Examples.wide, Any[Float64]),
                                   (Examples.links, Any[Union{Nothing, Examples.Link}]), (Examples.link, Any[Union{Nothing, Examples.Link}, Int]),
                                   (Examples.first_value, Any[Examples.Twig]))
                    open(out -> runsamples(f, types, 1, out), joinpath(dir, "samples"), "w")
                end
                # A counterexample of `refute`
                for (f, T) in ((Examples.links, Examples.Link), (Examples.first_value, Examples.Twig))
                    view = valueview(T)
                    outcome(f, (treeinput(viewkey(view), first(viewcodes(view))),))
                end
                doubtfulinput()
            end
            Base.invokelatest() do
                checksession(TOML.parsefile(joinpath(dir, "sampling.toml")), true)
                foreach(name -> constantprint(Examples, name, true), (:ORIGIN, :SIZES, :NAMES))
                codeprint([only(Base.methods(Examples.area))], "", true)
            end
            touch(joinpath(dir, "proved"))
            Base.invokelatest(checkall, source, dir, getpid())
        end
        # An import starts with empty tables.
        foreach(empty!, tables)
        foreach(((x, value),) -> x[] = value, values)
        Base.ACTIVE_PROJECT[] = project
    end
end
