use std.ii.{ parse, stringify, format }
src = ";; config\n{ :db/host '127.0.0.1', :db/ratio #rat \"1/3\", :db/tags #{:a, :b}, :skip #_ 99 :db/ok true }"
res = match parse src do
    | Ok v -> (stringify v, format src)
    | Err e -> (e, Err e)
end
res
