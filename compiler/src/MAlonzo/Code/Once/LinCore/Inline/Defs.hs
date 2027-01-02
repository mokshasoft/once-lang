{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.Inline.Defs where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Data.String.Properties
import qualified MAlonzo.Code.Once.Compile.Source
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Context
import qualified MAlonzo.Code.Once.Spec.Grade
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Theory
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Surface.Syntax
import qualified MAlonzo.Code.Once.Type.DecEq
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.Inline.Defs.Bodies
d_Bodies_8 :: ()
d_Bodies_8 = erased
-- Once.LinCore.Inline.Defs.uses
d_uses_22 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 -> Integer
d_uses_22 v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_uses_22 v0 v5 v6
du_uses_22 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 -> Integer
du_uses_22 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Surface.Syntax.C_var_20 v5 -> coe (0 :: Integer)
      MAlonzo.Code.Once.Surface.Syntax.C_lam_38 v6 v12
        -> case coe v1 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v13 v14 v15
               -> coe du_uses_22 (coe v0) (coe v15) (coe v12)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_app_54 v5 v6 v7 v9 v10 v11
        -> coe
             addInt
             (coe
                du_uses_22 (coe v0)
                (coe
                   MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v7)
                   (coe
                      MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 (coe v9)
                      (coe
                         MAlonzo.Code.Once.Spec.Grade.C_fin_42
                         (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                   (coe v1))
                (coe v10))
             (coe du_uses_22 (coe v0) (coe v7) (coe v11))
      MAlonzo.Code.Once.Surface.Syntax.C_effApp_74 v5 v6 v7 v9 v11 v12 v13
        -> case coe v1 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v14 v15 v16
               -> case coe v15 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v17 v18
                      -> coe
                           addInt
                           (coe
                              du_uses_22 (coe v0)
                              (coe
                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v7)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 (coe v9) (coe v18))
                                 (coe v16))
                              (coe v12))
                           (coe du_uses_22 (coe v0) (coe v7) (coe v13))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_pair_88 v5 v6 v9 v10
        -> case coe v1 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v11 v12
               -> coe
                    addInt (coe du_uses_22 (coe v0) (coe v11) (coe v9))
                    (coe du_uses_22 (coe v0) (coe v12) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_fst''_100 v7 v8
        -> coe
             du_uses_22 (coe v0)
             (coe MAlonzo.Code.Once.Spec.Type.C__'42'__22 (coe v1) (coe v7))
             (coe v8)
      MAlonzo.Code.Once.Surface.Syntax.C_snd''_112 v6 v8
        -> coe
             du_uses_22 (coe v0)
             (coe MAlonzo.Code.Once.Spec.Type.C__'42'__22 (coe v6) (coe v1))
             (coe v8)
      MAlonzo.Code.Once.Surface.Syntax.C_inl''_124 v8
        -> case coe v1 of
             MAlonzo.Code.Once.Spec.Type.C__'43'__24 v9 v10
               -> coe du_uses_22 (coe v0) (coe v9) (coe v8)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_inr''_136 v8
        -> case coe v1 of
             MAlonzo.Code.Once.Spec.Type.C__'43'__24 v9 v10
               -> coe du_uses_22 (coe v0) (coe v10) (coe v8)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_case''_158 v5 v6 v7 v8 v9 v10 v11 v13 v14 v15
        -> coe
             addInt
             (coe
                addInt
                (coe
                   du_uses_22 (coe v0)
                   (coe MAlonzo.Code.Once.Spec.Type.C__'43'__24 (coe v10) (coe v11))
                   (coe v13))
                (coe du_uses_22 (coe v0) (coe v1) (coe v14)))
             (coe du_uses_22 (coe v0) (coe v1) (coe v15))
      MAlonzo.Code.Once.Surface.Syntax.C_unit_164 -> coe (0 :: Integer)
      MAlonzo.Code.Once.Surface.Syntax.C_absurd_174 v7
        -> coe
             du_uses_22 (coe v0) (coe MAlonzo.Code.Once.Spec.Type.C_Void_20)
             (coe v7)
      MAlonzo.Code.Once.Surface.Syntax.C_let''_190 v5 v6 v7 v8 v10 v11
        -> coe
             addInt (coe du_uses_22 (coe v0) (coe v1) (coe v11))
             (coe du_uses_22 (coe v0) (coe v8) (coe v10))
      MAlonzo.Code.Once.Surface.Syntax.C_int_196 v5 -> coe (0 :: Integer)
      MAlonzo.Code.Once.Surface.Syntax.C_float_204 v5
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Surface.Syntax.C_num_218 v6 v7 v8 v9 v10 v11
        -> coe
             du_uses_22 (coe v0)
             (coe MAlonzo.Code.Once.Spec.Theory.du_symDom_86 (coe v6) (coe v8))
             (coe v11)
      MAlonzo.Code.Once.Surface.Syntax.C_coerce_230 v6 v8 v9
        -> coe du_uses_22 (coe v0) (coe v6) (coe v9)
      MAlonzo.Code.Once.Surface.Syntax.C_sigOp_238 v5 v6 v7
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Surface.Syntax.C_closure_246 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.String.Properties.d__'61''61'__86 (coe v6)
                (coe v0))
             (coe (1 :: Integer)) (coe (0 :: Integer))
      MAlonzo.Code.Once.Surface.Syntax.C_poly_256 v5
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Surface.Syntax.C_closed_264 v6
        -> coe du_uses_22 (coe v0) (coe v1) (coe v6)
      MAlonzo.Code.Once.Surface.Syntax.C_lift'45'morphism_276 v8
        -> coe (0 :: Integer)
      MAlonzo.Code.Once.Surface.Syntax.C_morph'45'app_288 v5 v6 v8 v9
        -> coe du_uses_22 (coe v0) (coe v6) (coe v9)
      MAlonzo.Code.Once.Surface.Syntax.C_comp''_306 v5 v6 v8 v11 v12
        -> case coe v1 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v13 v14 v15
               -> case coe v14 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v16 v17
                      -> coe
                           addInt
                           (coe
                              du_uses_22 (coe v0)
                              (coe
                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v8)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                    (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v17))
                                 (coe v15))
                              (coe v11))
                           (coe
                              du_uses_22 (coe v0)
                              (coe
                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v13)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                    (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v17))
                                 (coe v8))
                              (coe v12))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_copair''_324 v5 v6 v11 v12
        -> case coe v1 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v13 v14 v15
               -> case coe v13 of
                    MAlonzo.Code.Once.Spec.Type.C__'43'__24 v16 v17
                      -> case coe v14 of
                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v18 v19
                             -> coe
                                  addInt
                                  (coe
                                     du_uses_22 (coe v0)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v16)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v19))
                                        (coe v15))
                                     (coe v11))
                                  (coe
                                     du_uses_22 (coe v0)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v17)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v19))
                                        (coe v15))
                                     (coe v12))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_fork''_342 v5 v6 v11 v12
        -> case coe v1 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v13 v14 v15
               -> case coe v14 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v16 v17
                      -> case coe v15 of
                           MAlonzo.Code.Once.Spec.Type.C__'42'__22 v18 v19
                             -> coe
                                  addInt
                                  (coe
                                     du_uses_22 (coe v0)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v13)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v17))
                                        (coe v18))
                                     (coe v11))
                                  (coe
                                     du_uses_22 (coe v0)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v13)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v17))
                                        (coe v19))
                                     (coe v12))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_curry''_360 v11
        -> case coe v1 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v12 v13 v14
               -> case coe v14 of
                    MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v15 v16 v17
                      -> case coe v16 of
                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v18 v19
                             -> coe
                                  du_uses_22 (coe v0)
                                  (coe
                                     MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'42'__22 (coe v12) (coe v15))
                                     (coe
                                        MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                        (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v19))
                                     (coe v17))
                                  (coe v11)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_cata_378 v5 v7 v10 v11 v12
        -> case coe v1 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v13 v14 v15
               -> case coe v13 of
                    MAlonzo.Code.Once.Spec.Type.C_μ_28 v16
                      -> case coe v14 of
                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v17 v18
                             -> coe
                                  du_uses_22 (coe v0)
                                  (coe
                                     MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.du_'10214'_'10215'F_50 (coe v16)
                                        (coe v15))
                                     (coe
                                        MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                        (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v18))
                                     (coe v15))
                                  (coe v12)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_ana_396 v5 v7 v11 v12
        -> case coe v1 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v13 v14 v15
               -> case coe v15 of
                    MAlonzo.Code.Once.Spec.Type.C_ν_30 v16 v17
                      -> coe
                           du_uses_22 (coe v0)
                           (coe
                              MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v13)
                              (coe
                                 MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                 (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                 (coe MAlonzo.Code.Once.Spec.Grade.C_fin_42 (coe v17)))
                              (coe
                                 MAlonzo.Code.Once.Spec.Type.du_'10214'_'10215'F_50 (coe v16)
                                 (coe v13)))
                           (coe v12)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_loop_408 v5 v8
        -> case coe v1 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v9 v10 v11
               -> coe
                    du_uses_22 (coe v0)
                    (coe
                       MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v9)
                       (coe
                          MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                          (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                          (coe
                             MAlonzo.Code.Once.Spec.Grade.C_fin_42
                             (coe MAlonzo.Code.Once.Spec.Grade.C_act'7584'_38)))
                       (coe MAlonzo.Code.Once.Spec.Type.C__'43'__24 (coe v11) (coe v9)))
                    (coe v8)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Inline.Defs.big
d_big_180 :: Integer
d_big_180 = coe (100 :: Integer)
-- Once.LinCore.Inline.Defs.weight
d_weight_192 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 -> Integer
d_weight_192 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_weight_192 v4 v5
du_weight_192 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 -> Integer
du_weight_192 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.Surface.Syntax.C_var_20 v4 -> coe (1 :: Integer)
      MAlonzo.Code.Once.Surface.Syntax.C_lam_38 v5 v11
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v12 v13 v14
               -> coe du_weight_192 (coe v14) (coe v11)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_app_54 v4 v5 v6 v8 v9 v10
        -> coe d_big_180
      MAlonzo.Code.Once.Surface.Syntax.C_effApp_74 v4 v5 v6 v8 v10 v11 v12
        -> coe d_big_180
      MAlonzo.Code.Once.Surface.Syntax.C_pair_88 v4 v5 v8 v9
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v10 v11
               -> coe
                    addInt
                    (coe
                       addInt (coe (1 :: Integer)) (coe du_weight_192 (coe v10) (coe v8)))
                    (coe du_weight_192 (coe v11) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_fst''_100 v6 v7
        -> coe
             addInt (coe (1 :: Integer))
             (coe
                du_weight_192
                (coe MAlonzo.Code.Once.Spec.Type.C__'42'__22 (coe v0) (coe v6))
                (coe v7))
      MAlonzo.Code.Once.Surface.Syntax.C_snd''_112 v5 v7
        -> coe
             addInt (coe (1 :: Integer))
             (coe
                du_weight_192
                (coe MAlonzo.Code.Once.Spec.Type.C__'42'__22 (coe v5) (coe v0))
                (coe v7))
      MAlonzo.Code.Once.Surface.Syntax.C_inl''_124 v7
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'43'__24 v8 v9
               -> coe
                    addInt (coe (1 :: Integer)) (coe du_weight_192 (coe v8) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_inr''_136 v7
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'43'__24 v8 v9
               -> coe
                    addInt (coe (1 :: Integer)) (coe du_weight_192 (coe v9) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_case''_158 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14
        -> coe d_big_180
      MAlonzo.Code.Once.Surface.Syntax.C_unit_164 -> coe (1 :: Integer)
      MAlonzo.Code.Once.Surface.Syntax.C_absurd_174 v6
        -> coe
             addInt (coe (1 :: Integer))
             (coe
                du_weight_192 (coe MAlonzo.Code.Once.Spec.Type.C_Void_20) (coe v6))
      MAlonzo.Code.Once.Surface.Syntax.C_let''_190 v4 v5 v6 v7 v9 v10
        -> coe
             addInt (coe du_weight_192 (coe v0) (coe v10))
             (coe du_weight_192 (coe v7) (coe v9))
      MAlonzo.Code.Once.Surface.Syntax.C_int_196 v4 -> coe (1 :: Integer)
      MAlonzo.Code.Once.Surface.Syntax.C_float_204 v4
        -> coe (1 :: Integer)
      MAlonzo.Code.Once.Surface.Syntax.C_num_218 v5 v6 v7 v8 v9 v10
        -> coe d_big_180
      MAlonzo.Code.Once.Surface.Syntax.C_coerce_230 v5 v7 v8
        -> coe du_weight_192 (coe v5) (coe v8)
      MAlonzo.Code.Once.Surface.Syntax.C_sigOp_238 v4 v5 v6
        -> coe d_big_180
      MAlonzo.Code.Once.Surface.Syntax.C_closure_246 v5 -> coe d_big_180
      MAlonzo.Code.Once.Surface.Syntax.C_poly_256 v4 -> coe d_big_180
      MAlonzo.Code.Once.Surface.Syntax.C_closed_264 v5
        -> coe du_weight_192 (coe v0) (coe v5)
      MAlonzo.Code.Once.Surface.Syntax.C_lift'45'morphism_276 v7
        -> coe (1 :: Integer)
      MAlonzo.Code.Once.Surface.Syntax.C_morph'45'app_288 v4 v5 v7 v8
        -> coe
             addInt (coe (1 :: Integer)) (coe du_weight_192 (coe v5) (coe v8))
      MAlonzo.Code.Once.Surface.Syntax.C_comp''_306 v4 v5 v7 v10 v11
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v12 v13 v14
               -> case coe v13 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v15 v16
                      -> coe
                           addInt
                           (coe
                              du_weight_192
                              (coe
                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v7)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                    (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v16))
                                 (coe v14))
                              (coe v10))
                           (coe
                              du_weight_192
                              (coe
                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v12)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                    (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v16))
                                 (coe v7))
                              (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_copair''_324 v4 v5 v10 v11
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v12 v13 v14
               -> case coe v12 of
                    MAlonzo.Code.Once.Spec.Type.C__'43'__24 v15 v16
                      -> case coe v13 of
                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v17 v18
                             -> coe
                                  addInt
                                  (coe
                                     addInt (coe (1 :: Integer))
                                     (coe
                                        du_weight_192
                                        (coe
                                           MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                           (coe v15)
                                           (coe
                                              MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                              (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                              (coe v18))
                                           (coe v14))
                                        (coe v10)))
                                  (coe
                                     du_weight_192
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v16)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v18))
                                        (coe v14))
                                     (coe v11))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_fork''_342 v4 v5 v10 v11
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v12 v13 v14
               -> case coe v13 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v15 v16
                      -> case coe v14 of
                           MAlonzo.Code.Once.Spec.Type.C__'42'__22 v17 v18
                             -> coe
                                  addInt
                                  (coe
                                     addInt (coe (1 :: Integer))
                                     (coe
                                        du_weight_192
                                        (coe
                                           MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                           (coe v12)
                                           (coe
                                              MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                              (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                              (coe v16))
                                           (coe v17))
                                        (coe v10)))
                                  (coe
                                     du_weight_192
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v12)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v16))
                                        (coe v18))
                                     (coe v11))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_curry''_360 v10
        -> case coe v0 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v11 v12 v13
               -> case coe v13 of
                    MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v14 v15 v16
                      -> case coe v15 of
                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v17 v18
                             -> coe
                                  du_weight_192
                                  (coe
                                     MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'42'__22 (coe v11) (coe v14))
                                     (coe
                                        MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                        (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v18))
                                     (coe v16))
                                  (coe v10)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_cata_378 v4 v6 v9 v10 v11
        -> coe d_big_180
      MAlonzo.Code.Once.Surface.Syntax.C_ana_396 v4 v6 v10 v11
        -> coe d_big_180
      MAlonzo.Code.Once.Surface.Syntax.C_loop_408 v4 v7 -> coe d_big_180
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Inline.Defs.small
d_small_290 ::
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 -> Bool
d_small_290 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
      (coe
         du_weight_192
         (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v0))
         (coe
            MAlonzo.Code.Once.Compile.Source.d_expr_38
            (coe MAlonzo.Code.Once.Compile.Source.d_csSrc_70 (coe v0))))
      (coe (4 :: Integer))
-- Once.LinCore.Inline.Defs.srcUses
d_srcUses_294 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 -> Integer
d_srcUses_294 v0 v1
  = coe
      du_uses_22 (coe v0)
      (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v1))
      (coe
         MAlonzo.Code.Once.Compile.Source.d_expr_38
         (coe MAlonzo.Code.Once.Compile.Source.d_csSrc_70 (coe v1)))
-- Once.LinCore.Inline.Defs.usesIn
d_usesIn_300 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] -> Integer
d_usesIn_300 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe d_usesIn_300 (coe v0) (coe v3))
             (coe d_srcUses_294 (coe v0) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Inline.Defs.atType
d_atType_314 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  Maybe MAlonzo.Code.Once.Surface.Syntax.T_Expr_10
d_atType_314 ~v0 ~v1 v2 v3 = du_atType_314 v2 v3
du_atType_314 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  Maybe MAlonzo.Code.Once.Surface.Syntax.T_Expr_10
du_atType_314 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then coe
                    seq (coe v3)
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1))
             else coe
                    seq (coe v3) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Inline.Defs.pick
d_pick_326 ::
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.Surface.Syntax.T_Expr_10
d_pick_326 v0 v1 v2
  = case coe v0 of
      0 -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                      -> coe
                           du_atType_314
                           (coe
                              MAlonzo.Code.Once.Type.DecEq.d__'8799'T__228 (coe (0 :: Integer))
                              (coe v4) (coe v1))
                           (coe v5)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.Inline.Defs.find
d_find_340 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_find_340 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       MAlonzo.Code.Data.String.Properties.d__'61''61'__86 (coe v0)
                       (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe d_find_340 (coe v0) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Inline.Defs.orClosure
d_orClosure_360 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  Maybe MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10
d_orClosure_360 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_orClosure_360 v4 v5
du_orClosure_360 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  Maybe MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10
du_orClosure_360 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe MAlonzo.Code.Once.Surface.Syntax.C_closed_264 v2
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Once.Surface.Syntax.C_closure_246 v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Inline.Defs.inl
d_inl_378 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Context.T_Ctx_8 ->
  MAlonzo.Code.Once.Spec.Context.T_Usage_34 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10
d_inl_378 v0 v1 v2 ~v3 ~v4 ~v5 v6 v7 = du_inl_378 v0 v1 v2 v6 v7
du_inl_378 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10 ->
  MAlonzo.Code.Once.Surface.Syntax.T_Expr_10
du_inl_378 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.Surface.Syntax.C_var_20 v7
        -> coe MAlonzo.Code.Once.Surface.Syntax.C_var_20 v7
      MAlonzo.Code.Once.Surface.Syntax.C_lam_38 v8 v14
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v15 v16 v17
               -> coe
                    MAlonzo.Code.Once.Surface.Syntax.C_lam_38 v8
                    (coe
                       du_inl_378 (coe v0)
                       (coe
                          MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                          (coe
                             MAlonzo.Code.Once.SourcePath.C_step_58
                             (coe MAlonzo.Code.Once.SourcePath.C_f'45'lam_6)
                             (coe (0 :: Integer))))
                       (coe v2) (coe v17) (coe v14))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_app_54 v7 v8 v9 v11 v12 v13
        -> coe
             MAlonzo.Code.Once.Surface.Syntax.C_app_54 v7 v8 v9 v11
             (coe
                du_inl_378 (coe v0)
                (coe
                   MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                   (coe
                      MAlonzo.Code.Once.SourcePath.C_step_58
                      (coe MAlonzo.Code.Once.SourcePath.C_f'45'app_8)
                      (coe (0 :: Integer))))
                (coe v2)
                (coe
                   MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v9)
                   (coe
                      MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 (coe v11)
                      (coe
                         MAlonzo.Code.Once.Spec.Grade.C_fin_42
                         (coe MAlonzo.Code.Once.Spec.Grade.C_pure'7584'_36)))
                   (coe v3))
                (coe v12))
             (coe
                du_inl_378 (coe v0)
                (coe
                   MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                   (coe
                      MAlonzo.Code.Once.SourcePath.C_step_58
                      (coe MAlonzo.Code.Once.SourcePath.C_f'45'app_8)
                      (coe (1 :: Integer))))
                (coe v2) (coe v9) (coe v13))
      MAlonzo.Code.Once.Surface.Syntax.C_effApp_74 v7 v8 v9 v11 v13 v14 v15
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v16 v17 v18
               -> case coe v17 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v19 v20
                      -> coe
                           MAlonzo.Code.Once.Surface.Syntax.C_effApp_74 v7 v8 v9 v11 v13
                           (coe
                              du_inl_378 (coe v0)
                              (coe
                                 MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                                 (coe
                                    MAlonzo.Code.Once.SourcePath.C_step_58
                                    (coe MAlonzo.Code.Once.SourcePath.C_f'45'effApp_10)
                                    (coe (0 :: Integer))))
                              (coe v2)
                              (coe
                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v9)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 (coe v11)
                                    (coe v20))
                                 (coe v18))
                              (coe v14))
                           (coe
                              du_inl_378 (coe v0)
                              (coe
                                 MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                                 (coe
                                    MAlonzo.Code.Once.SourcePath.C_step_58
                                    (coe MAlonzo.Code.Once.SourcePath.C_f'45'effApp_10)
                                    (coe (1 :: Integer))))
                              (coe v2) (coe v9) (coe v15))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_pair_88 v7 v8 v11 v12
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Type.C__'42'__22 v13 v14
               -> coe
                    MAlonzo.Code.Once.Surface.Syntax.C_pair_88 v7 v8
                    (coe
                       du_inl_378 (coe v0)
                       (coe
                          MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                          (coe
                             MAlonzo.Code.Once.SourcePath.C_step_58
                             (coe MAlonzo.Code.Once.SourcePath.C_f'45'pair_12)
                             (coe (0 :: Integer))))
                       (coe v2) (coe v13) (coe v11))
                    (coe
                       du_inl_378 (coe v0)
                       (coe
                          MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                          (coe
                             MAlonzo.Code.Once.SourcePath.C_step_58
                             (coe MAlonzo.Code.Once.SourcePath.C_f'45'pair_12)
                             (coe (1 :: Integer))))
                       (coe v2) (coe v14) (coe v12))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_fst''_100 v9 v10
        -> coe
             MAlonzo.Code.Once.Surface.Syntax.C_fst''_100 v9
             (coe
                du_inl_378 (coe v0)
                (coe
                   MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                   (coe
                      MAlonzo.Code.Once.SourcePath.C_step_58
                      (coe MAlonzo.Code.Once.SourcePath.C_f'45'fst_14)
                      (coe (0 :: Integer))))
                (coe v2)
                (coe MAlonzo.Code.Once.Spec.Type.C__'42'__22 (coe v3) (coe v9))
                (coe v10))
      MAlonzo.Code.Once.Surface.Syntax.C_snd''_112 v8 v10
        -> coe
             MAlonzo.Code.Once.Surface.Syntax.C_snd''_112 v8
             (coe
                du_inl_378 (coe v0)
                (coe
                   MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                   (coe
                      MAlonzo.Code.Once.SourcePath.C_step_58
                      (coe MAlonzo.Code.Once.SourcePath.C_f'45'snd_16)
                      (coe (0 :: Integer))))
                (coe v2)
                (coe MAlonzo.Code.Once.Spec.Type.C__'42'__22 (coe v8) (coe v3))
                (coe v10))
      MAlonzo.Code.Once.Surface.Syntax.C_inl''_124 v10
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Type.C__'43'__24 v11 v12
               -> coe
                    MAlonzo.Code.Once.Surface.Syntax.C_inl''_124
                    (coe
                       du_inl_378 (coe v0)
                       (coe
                          MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                          (coe
                             MAlonzo.Code.Once.SourcePath.C_step_58
                             (coe MAlonzo.Code.Once.SourcePath.C_f'45'inl_18)
                             (coe (0 :: Integer))))
                       (coe v2) (coe v11) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_inr''_136 v10
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Type.C__'43'__24 v11 v12
               -> coe
                    MAlonzo.Code.Once.Surface.Syntax.C_inr''_136
                    (coe
                       du_inl_378 (coe v0)
                       (coe
                          MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                          (coe
                             MAlonzo.Code.Once.SourcePath.C_step_58
                             (coe MAlonzo.Code.Once.SourcePath.C_f'45'inr_20)
                             (coe (0 :: Integer))))
                       (coe v2) (coe v12) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_case''_158 v7 v8 v9 v10 v11 v12 v13 v15 v16 v17
        -> coe
             MAlonzo.Code.Once.Surface.Syntax.C_case''_158 v7 v8 v9 v10 v11 v12
             v13
             (coe
                du_inl_378 (coe v0)
                (coe
                   MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                   (coe
                      MAlonzo.Code.Once.SourcePath.C_step_58
                      (coe MAlonzo.Code.Once.SourcePath.C_f'45'case_22)
                      (coe (0 :: Integer))))
                (coe v2)
                (coe MAlonzo.Code.Once.Spec.Type.C__'43'__24 (coe v12) (coe v13))
                (coe v15))
             (coe
                du_inl_378 (coe v0)
                (coe
                   MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                   (coe
                      MAlonzo.Code.Once.SourcePath.C_step_58
                      (coe MAlonzo.Code.Once.SourcePath.C_f'45'case_22)
                      (coe (1 :: Integer))))
                (coe v2) (coe v3) (coe v16))
             (coe
                du_inl_378 (coe v0)
                (coe
                   MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                   (coe
                      MAlonzo.Code.Once.SourcePath.C_step_58
                      (coe MAlonzo.Code.Once.SourcePath.C_f'45'case_22)
                      (coe (2 :: Integer))))
                (coe v2) (coe v3) (coe v17))
      MAlonzo.Code.Once.Surface.Syntax.C_unit_164
        -> coe MAlonzo.Code.Once.Surface.Syntax.C_unit_164
      MAlonzo.Code.Once.Surface.Syntax.C_absurd_174 v9
        -> coe
             MAlonzo.Code.Once.Surface.Syntax.C_absurd_174
             (coe
                du_inl_378 (coe v0)
                (coe
                   MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                   (coe
                      MAlonzo.Code.Once.SourcePath.C_step_58
                      (coe MAlonzo.Code.Once.SourcePath.C_f'45'absurd_24)
                      (coe (0 :: Integer))))
                (coe v2) (coe MAlonzo.Code.Once.Spec.Type.C_Void_20) (coe v9))
      MAlonzo.Code.Once.Surface.Syntax.C_let''_190 v7 v8 v9 v10 v12 v13
        -> coe
             MAlonzo.Code.Once.Surface.Syntax.C_let''_190 v7 v8 v9 v10
             (coe
                du_inl_378 (coe v0)
                (coe
                   MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                   (coe
                      MAlonzo.Code.Once.SourcePath.C_step_58
                      (coe MAlonzo.Code.Once.SourcePath.C_f'45'let_26)
                      (coe (0 :: Integer))))
                (coe v2) (coe v10) (coe v12))
             (coe
                du_inl_378 (coe v0)
                (coe
                   MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                   (coe
                      MAlonzo.Code.Once.SourcePath.C_step_58
                      (coe MAlonzo.Code.Once.SourcePath.C_f'45'let_26)
                      (coe (1 :: Integer))))
                (coe v2) (coe v3) (coe v13))
      MAlonzo.Code.Once.Surface.Syntax.C_int_196 v7
        -> coe MAlonzo.Code.Once.Surface.Syntax.C_int_196 v7
      MAlonzo.Code.Once.Surface.Syntax.C_float_204 v7
        -> coe MAlonzo.Code.Once.Surface.Syntax.C_float_204 v7
      MAlonzo.Code.Once.Surface.Syntax.C_num_218 v8 v9 v10 v11 v12 v13
        -> coe
             MAlonzo.Code.Once.Surface.Syntax.C_num_218 v8 v9 v10 v11 v12
             (coe
                du_inl_378 (coe v0)
                (coe
                   MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                   (coe
                      MAlonzo.Code.Once.SourcePath.C_step_58
                      (coe MAlonzo.Code.Once.SourcePath.C_f'45'num_28)
                      (coe (0 :: Integer))))
                (coe v2)
                (coe MAlonzo.Code.Once.Spec.Theory.du_symDom_86 (coe v8) (coe v10))
                (coe v13))
      MAlonzo.Code.Once.Surface.Syntax.C_coerce_230 v8 v10 v11
        -> coe
             MAlonzo.Code.Once.Surface.Syntax.C_coerce_230 v8 v10
             (coe du_inl_378 (coe v0) (coe v1) (coe v2) (coe v8) (coe v11))
      MAlonzo.Code.Once.Surface.Syntax.C_sigOp_238 v7 v8 v9
        -> coe MAlonzo.Code.Once.Surface.Syntax.C_sigOp_238 v7 v8 v9
      MAlonzo.Code.Once.Surface.Syntax.C_closure_246 v8
        -> coe
             du_orClosure_360 (coe v8)
             (coe
                d_pick_326 (coe v2) (coe v3) (coe d_find_340 (coe v8) (coe v0)))
      MAlonzo.Code.Once.Surface.Syntax.C_poly_256 v7
        -> coe MAlonzo.Code.Once.Surface.Syntax.C_poly_256 v7
      MAlonzo.Code.Once.Surface.Syntax.C_closed_264 v8
        -> coe
             MAlonzo.Code.Once.Surface.Syntax.C_closed_264
             (coe du_inl_378 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8))
      MAlonzo.Code.Once.Surface.Syntax.C_lift'45'morphism_276 v10
        -> coe MAlonzo.Code.Once.Surface.Syntax.C_lift'45'morphism_276 v10
      MAlonzo.Code.Once.Surface.Syntax.C_morph'45'app_288 v7 v8 v10 v11
        -> coe
             MAlonzo.Code.Once.Surface.Syntax.C_morph'45'app_288 v7 v8 v10
             (coe
                du_inl_378 (coe v0)
                (coe
                   MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                   (coe
                      MAlonzo.Code.Once.SourcePath.C_step_58
                      (coe MAlonzo.Code.Once.SourcePath.C_f'45'morphApp_32)
                      (coe (0 :: Integer))))
                (coe v2) (coe v8) (coe v11))
      MAlonzo.Code.Once.Surface.Syntax.C_comp''_306 v7 v8 v10 v13 v14
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v15 v16 v17
               -> case coe v16 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v18 v19
                      -> coe
                           MAlonzo.Code.Once.Surface.Syntax.C_comp''_306 v7 v8 v10
                           (coe
                              du_inl_378 (coe v0)
                              (coe
                                 MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                                 (coe
                                    MAlonzo.Code.Once.SourcePath.C_step_58
                                    (coe MAlonzo.Code.Once.SourcePath.C_f'45'comp_34)
                                    (coe (0 :: Integer))))
                              (coe v2)
                              (coe
                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v10)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                    (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v19))
                                 (coe v17))
                              (coe v13))
                           (coe
                              du_inl_378 (coe v0)
                              (coe
                                 MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                                 (coe
                                    MAlonzo.Code.Once.SourcePath.C_step_58
                                    (coe MAlonzo.Code.Once.SourcePath.C_f'45'comp_34)
                                    (coe (1 :: Integer))))
                              (coe v2)
                              (coe
                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v15)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                    (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v19))
                                 (coe v10))
                              (coe v14))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_copair''_324 v7 v8 v13 v14
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v15 v16 v17
               -> case coe v15 of
                    MAlonzo.Code.Once.Spec.Type.C__'43'__24 v18 v19
                      -> case coe v16 of
                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v20 v21
                             -> coe
                                  MAlonzo.Code.Once.Surface.Syntax.C_copair''_324 v7 v8
                                  (coe
                                     du_inl_378 (coe v0)
                                     (coe
                                        MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.SourcePath.C_step_58
                                           (coe MAlonzo.Code.Once.SourcePath.C_f'45'copair_36)
                                           (coe (0 :: Integer))))
                                     (coe v2)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v18)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v21))
                                        (coe v17))
                                     (coe v13))
                                  (coe
                                     du_inl_378 (coe v0)
                                     (coe
                                        MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.SourcePath.C_step_58
                                           (coe MAlonzo.Code.Once.SourcePath.C_f'45'copair_36)
                                           (coe (1 :: Integer))))
                                     (coe v2)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v19)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v21))
                                        (coe v17))
                                     (coe v14))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_fork''_342 v7 v8 v13 v14
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v15 v16 v17
               -> case coe v16 of
                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v18 v19
                      -> case coe v17 of
                           MAlonzo.Code.Once.Spec.Type.C__'42'__22 v20 v21
                             -> coe
                                  MAlonzo.Code.Once.Surface.Syntax.C_fork''_342 v7 v8
                                  (coe
                                     du_inl_378 (coe v0)
                                     (coe
                                        MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.SourcePath.C_step_58
                                           (coe MAlonzo.Code.Once.SourcePath.C_f'45'fork_38)
                                           (coe (0 :: Integer))))
                                     (coe v2)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v15)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v19))
                                        (coe v20))
                                     (coe v13))
                                  (coe
                                     du_inl_378 (coe v0)
                                     (coe
                                        MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.SourcePath.C_step_58
                                           (coe MAlonzo.Code.Once.SourcePath.C_f'45'fork_38)
                                           (coe (1 :: Integer))))
                                     (coe v2)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v15)
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v19))
                                        (coe v21))
                                     (coe v14))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_curry''_360 v13
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v14 v15 v16
               -> case coe v16 of
                    MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v17 v18 v19
                      -> case coe v18 of
                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v20 v21
                             -> coe
                                  MAlonzo.Code.Once.Surface.Syntax.C_curry''_360
                                  (coe
                                     du_inl_378 (coe v0)
                                     (coe
                                        MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.SourcePath.C_step_58
                                           (coe MAlonzo.Code.Once.SourcePath.C_f'45'curry_40)
                                           (coe (0 :: Integer))))
                                     (coe v2)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                        (coe
                                           MAlonzo.Code.Once.Spec.Type.C__'42'__22 (coe v14)
                                           (coe v17))
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v21))
                                        (coe v19))
                                     (coe v13))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_cata_378 v7 v9 v12 v13 v14
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v15 v16 v17
               -> case coe v15 of
                    MAlonzo.Code.Once.Spec.Type.C_μ_28 v18
                      -> case coe v16 of
                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90 v19 v20
                             -> coe
                                  MAlonzo.Code.Once.Surface.Syntax.C_cata_378 v7 v9 v1 v13
                                  (coe
                                     du_inl_378 (coe v0)
                                     (coe
                                        MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.SourcePath.C_step_58
                                           (coe MAlonzo.Code.Once.SourcePath.C_f'45'cata_42)
                                           (coe (0 :: Integer))))
                                     (coe v2)
                                     (coe
                                        MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26
                                        (coe
                                           MAlonzo.Code.Once.Spec.Type.du_'10214'_'10215'F_50
                                           (coe v18) (coe v17))
                                        (coe
                                           MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                           (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12) (coe v20))
                                        (coe v17))
                                     (coe v14))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_ana_396 v7 v9 v13 v14
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v15 v16 v17
               -> case coe v17 of
                    MAlonzo.Code.Once.Spec.Type.C_ν_30 v18 v19
                      -> coe
                           MAlonzo.Code.Once.Surface.Syntax.C_ana_396 v7 v9 v13
                           (coe
                              du_inl_378 (coe v0)
                              (coe
                                 MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                                 (coe
                                    MAlonzo.Code.Once.SourcePath.C_step_58
                                    (coe MAlonzo.Code.Once.SourcePath.C_f'45'ana_44)
                                    (coe (0 :: Integer))))
                              (coe v2)
                              (coe
                                 MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v15)
                                 (coe
                                    MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                                    (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                                    (coe MAlonzo.Code.Once.Spec.Grade.C_fin_42 (coe v19)))
                                 (coe
                                    MAlonzo.Code.Once.Spec.Type.du_'10214'_'10215'F_50 (coe v18)
                                    (coe v15)))
                              (coe v14))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Surface.Syntax.C_loop_408 v7 v10
        -> case coe v3 of
             MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v11 v12 v13
               -> coe
                    MAlonzo.Code.Once.Surface.Syntax.C_loop_408 v7
                    (coe
                       du_inl_378 (coe v0)
                       (coe
                          MAlonzo.Code.Once.SourcePath.d__'9656'__74 (coe v1)
                          (coe
                             MAlonzo.Code.Once.SourcePath.C_step_58
                             (coe MAlonzo.Code.Once.SourcePath.C_f'45'loop_46)
                             (coe (0 :: Integer))))
                       (coe v2)
                       (coe
                          MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 (coe v11)
                          (coe
                             MAlonzo.Code.Once.Spec.Grade.C_mk'45'kind_90
                             (coe MAlonzo.Code.Once.Spec.Grade.C_Many_12)
                             (coe
                                MAlonzo.Code.Once.Spec.Grade.C_fin_42
                                (coe MAlonzo.Code.Once.Spec.Grade.C_act'7584'_38)))
                          (coe MAlonzo.Code.Once.Spec.Type.C__'43'__24 (coe v13) (coe v11)))
                       (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Inline.Defs.closedOf
d_closedOf_602 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Compile.Source.T_Src_8 ->
  Maybe MAlonzo.Code.Once.Surface.Syntax.T_Expr_10
d_closedOf_602 ~v0 v1 = du_closedOf_602 v1
du_closedOf_602 ::
  MAlonzo.Code.Once.Compile.Source.T_Src_8 ->
  Maybe MAlonzo.Code.Once.Surface.Syntax.T_Expr_10
du_closedOf_602 v0
  = case coe v0 of
      MAlonzo.Code.Once.Compile.Source.C_src_40 v1 v2 v3 v5 v6 v7
        -> let v8 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
           coe
             (case coe v1 of
                0 -> case coe v2 of
                       MAlonzo.Code.Once.Spec.Context.C_'8709'_12
                         -> case coe v3 of
                              MAlonzo.Code.Once.Spec.Context.C_'91''93'_36
                                -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v7)
                              _ -> coe v8
                       _ -> coe v8
                _ -> coe v8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Inline.Defs.inlSrc
d_inlSrc_614 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.Compile.Source.T_Src_8 ->
  MAlonzo.Code.Once.Compile.Source.T_Src_8
d_inlSrc_614 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Compile.Source.C_src_40 v4 v5 v6 v8 v9 v10
        -> coe
             MAlonzo.Code.Once.Compile.Source.C_src_40 v4 v5 v6 v8 v9
             (coe
                du_inl_378 (coe v1) (coe v2) (coe (0 :: Integer)) (coe v0)
                (coe v10))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Inline.Defs.bareOf
d_bareOf_628 ::
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_bareOf_628 v0
  = let v1 = "" :: Data.Text.Text in
    coe
      (case coe v0 of
         (:) v2 v3
           -> case coe v3 of
                [] -> coe v2
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.Inline.Defs.nameOf
d_nameOf_632 ::
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_nameOf_632 v0
  = coe
      d_bareOf_628
      (coe
         MAlonzo.Code.Once.Spec.Name.d_parts_10
         (coe MAlonzo.Code.Once.Compile.Source.d_csName_66 (coe v0)))
-- Once.LinCore.Inline.Defs.addBody
d_addBody_638 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_addBody_638 v0 v1 v2 v3
  = if coe v0
      then case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v6)))
                           (coe v3)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe v3
-- Once.LinCore.Inline.Defs.rootOf
d_rootOf_658 ::
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60
d_rootOf_658 v0
  = coe
      MAlonzo.Code.Once.SourcePath.C_at_70
      (coe
         MAlonzo.Code.Data.String.Base.d_intersperse_30
         ("." :: Data.Text.Text)
         (MAlonzo.Code.Once.Spec.Name.d_parts_10
            (coe MAlonzo.Code.Once.Compile.Source.d_csName_66 (coe v0))))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.Inline.Defs.inlCs
d_inlCs_662 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58
d_inlCs_662 v0 v1
  = coe
      MAlonzo.Code.Once.Compile.Source.C_mkCompiledSrc_72
      (coe MAlonzo.Code.Once.Compile.Source.d_csName_66 (coe v1))
      (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v1))
      (coe
         d_inlSrc_614
         (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v1))
         (coe v0) (coe d_rootOf_658 (coe v1))
         (coe MAlonzo.Code.Once.Compile.Source.d_csSrc_70 (coe v1)))
-- Once.LinCore.Inline.Defs.Decider
d_Decider_668 :: ()
d_Decider_668 = erased
-- Once.LinCore.Inline.Defs.pass
d_pass_670 ::
  (MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 -> Bool) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
d_pass_670 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe d_inlCs_662 (coe v1) (coe v3))
             (coe
                d_pass_670 (coe v0)
                (coe
                   d_addBody_638 (coe v0 v3) (coe d_nameOf_632 (coe v3))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                      (coe MAlonzo.Code.Once.Compile.Source.d_csType_68 (coe v3))
                      (coe
                         du_closedOf_602
                         (coe
                            MAlonzo.Code.Once.Compile.Source.d_csSrc_70
                            (coe d_inlCs_662 (coe v1) (coe v3)))))
                   (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Inline.Defs.choose
d_choose_684 ::
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58 -> Bool
d_choose_684 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe
         eqInt (coe d_usesIn_300 (coe d_nameOf_632 (coe v2)) (coe v1))
         (coe (1 :: Integer)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8744'__30
         (coe d_small_290 (coe v2)) (coe v0))
-- Once.LinCore.Inline.Defs.inlineDefs
d_inlineDefs_692 ::
  Bool ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58]
d_inlineDefs_692 v0 v1
  = coe
      d_pass_670 (coe d_choose_684 (coe v0) (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v1)
