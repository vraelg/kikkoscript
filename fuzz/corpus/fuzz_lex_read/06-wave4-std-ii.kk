use std.ii.{ parse, stringify, format }
src = "; config\n#:db{ :host '127.0.0.1', :ratio #rat \"1/3\", :tags #{:a, :b}, :skip #_ 99 :ok true }"
res = match parse src do
    | Ok v -> (stringify v, format src)
    | Err e -> (e, Err e)
end
res
