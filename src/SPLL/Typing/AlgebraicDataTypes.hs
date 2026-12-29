module SPLL.Typing.AlgebraicDataTypes (
  isPartialField,
  fieldRead,
  fieldReads,
  implicitFunctionRTypes,
  implicitFunctionsRTypeProg,
  adtCdfMessage,
  irADTDecl
) where
import SPLL.Lang.Types
import SPLL.Typing.RType
import SPLL.IR.Type (IRADTDecl(..))
import SPLL.IRTypeBridge (irTypeOfRType)

implicitFunctionsRTypeProg :: Program -> [(String, RType)]
implicitFunctionsRTypeProg Program {adts=adtDecls} = concatMap implicitFunctionRTypes adtDecls

-- | Whether a value of the type may lack its fields: it has several
-- constructors. The accessors of such a type answer a @Maybe@ in source
-- (@px :: Object -> Maybe Float@); a single constructor's always find their
-- field and answer it bare (task @no-partial-functions-total-adt-accessors@).
isPartialField :: ADTDecl -> Bool
isPartialField decl = length (constructors decl) > 1

-- | The @InjF@ that reads this field of the type and nothing else. That is the
-- accessor where the type has one constructor. Where it has several, it is the
-- partial read a @case@ makes behind the constructor's test, whose name
-- (@px!@) no source can spell.
fieldRead :: ADTDecl -> String -> String
fieldRead decl field = if isPartialField decl then field ++ "!" else field

-- | Every such @InjF@, with the constructor it reads and the field's position.
fieldReads :: [ADTDecl] -> [(String, (String, Int))]
fieldReads decls = [ (fieldRead decl f, (c, i)) | decl <- decls, (c, fields) <- constructors decl, (i, (f, _)) <- zip [0 ..] fields ]

implicitFunctionRTypes :: ADTDecl -> [(String, RType)]
implicitFunctionRTypes decl@ADTDecl{dataName=name, constructors=constrs} = concatMap (implicitFunctionRTypesConstr decl name) constrs

implicitFunctionRTypesConstr :: ADTDecl -> String -> ADTConstructorDecl -> [(String, RType)]
implicitFunctionRTypesConstr decl tyName (name, fields) =
  constructorRType tyName name (map snd fields) : isRType tyName name
  : [ accessorRType tyName (fieldRead decl f, rt) | (f, rt) <- fields ]
  ++ [ accessorRType tyName (f, TEither TUnit rt) | isPartialField decl, (f, rt) <- fields ]

constructorRType :: String -> String -> [RType] -> (String, RType)
constructorRType tyName name rts = (name, foldr TArrow (TADT tyName) rts)

accessorRType :: String -> (String, RType) -> (String, RType)
accessorRType tyName (name, rt) = (name, TADT tyName `TArrow` rt)

isRType :: String -> String -> (String, RType)
isRType tyName name = ("is" ++ name, TADT tyName `TArrow` TBool)

-- | What a @cdf()@ query says when the program it is asked about returns an
-- ADT. A cumulative distribution integrates along an order, and an ADT has
-- none: its constructors are an unordered sum, so there is no "at or below
-- @Node Leaf Leaf@" to accumulate. Defining one would mean fixing a
-- declaration order as semantics, which is a design decision rather than a
-- missing case, so the compiler refuses instead of inventing one. Point
-- queries (@p()@) are unaffected -- they compare structurally and need no
-- order. Pinned by TestRejection's @AdtCumulative@ group.
adtCdfMessage :: String -> String
adtCdfMessage tyName =
  "cdf(): no cumulative distribution is defined over the ADT '" ++ tyName
  ++ "' -- its constructors carry no order to integrate along. Use p() for a "
  ++ "point query on this program."

-- | The IR's view of a parsed declaration. A parsed declaration's fields are
-- all monomorphic, so a field with no 'IRType' is an internal error.
irADTDecl :: ADTDecl -> IRADTDecl
irADTDecl ADTDecl{dataName = n, constructors = cs} =
  IRADTDecl n [ (c, [ (f, ty f t) | (f, t) <- fields ]) | (c, fields) <- cs ]
  where
    ty f t = case irTypeOfRType t of
      Just it -> it
      Nothing -> error ("irADTDecl: field " ++ f ++ " of " ++ n ++ " has no IR type: " ++ show t)
