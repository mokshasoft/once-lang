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

module MAlonzo.Code.Once.LinCore.Events.FreeMonoid where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.All.Properties

-- Once.LinCore.Events.FreeMonoid._≼_
d__'8828'__18 a0 a1 a2 = ()
data T__'8828'__18
  = C_'91''93''8828'_24 | C_'8759''8828'_32 T__'8828'__18
-- Once.LinCore.Events.FreeMonoid.++-≼
d_'43''43''45''8828'_40 ::
  () ->
  [AgdaAny] ->
  [AgdaAny] -> [AgdaAny] -> T__'8828'__18 -> T__'8828'__18
d_'43''43''45''8828'_40 ~v0 v1 ~v2 ~v3 v4
  = du_'43''43''45''8828'_40 v1 v4
du_'43''43''45''8828'_40 ::
  [AgdaAny] -> T__'8828'__18 -> T__'8828'__18
du_'43''43''45''8828'_40 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             C_'8759''8828'_32 (coe du_'43''43''45''8828'_40 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FreeMonoid.Weave
d_Weave_56 a0 a1 a2 a3 a4 a5 = ()
data T_Weave_56
  = C_w'45''91''93'_64 | C_w'45'run_74 T_Weave_56 |
    C_w'45'tmp_84 T_Weave_56
-- Once.LinCore.Events.FreeMonoid.cmap-++
d_cmap'45''43''43'_92 ::
  () ->
  () ->
  (AgdaAny -> [AgdaAny]) ->
  [AgdaAny] ->
  [AgdaAny] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cmap'45''43''43'_92 = erased
-- Once.LinCore.Events.FreeMonoid.cmap-≼
d_cmap'45''8828'_114 ::
  () ->
  () ->
  (AgdaAny -> [AgdaAny]) ->
  [AgdaAny] -> [AgdaAny] -> T__'8828'__18 -> T__'8828'__18
d_cmap'45''8828'_114 ~v0 ~v1 v2 v3 v4 v5
  = du_cmap'45''8828'_114 v2 v3 v4 v5
du_cmap'45''8828'_114 ::
  (AgdaAny -> [AgdaAny]) ->
  [AgdaAny] -> [AgdaAny] -> T__'8828'__18 -> T__'8828'__18
du_cmap'45''8828'_114 v0 v1 v2 v3
  = case coe v3 of
      C_'91''93''8828'_24 -> coe C_'91''93''8828'_24
      C_'8759''8828'_32 v7
        -> case coe v1 of
             (:) v8 v9
               -> case coe v2 of
                    (:) v10 v11
                      -> coe
                           du_'43''43''45''8828'_40 (coe v0 v8)
                           (coe du_cmap'45''8828'_114 (coe v0) (coe v9) (coe v11) (coe v7))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FreeMonoid.cmap-weave
d_cmap'45'weave_136 ::
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny) ->
  (AgdaAny -> [AgdaAny]) ->
  (AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  [AgdaAny] ->
  [AgdaAny] ->
  [AgdaAny] ->
  T_Weave_56 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cmap'45'weave_136 = erased
-- Once.LinCore.Events.FreeMonoid.cmap-nil
d_cmap'45'nil_170 ::
  () ->
  () ->
  (AgdaAny -> [AgdaAny]) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cmap'45'nil_170 = erased
-- Once.LinCore.Events.FreeMonoid.cmap-id
d_cmap'45'id_190 ::
  () ->
  (AgdaAny -> [AgdaAny]) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cmap'45'id_190 = erased
-- Once.LinCore.Events.FreeMonoid.foldl-weave
d_foldl'45'weave_224 ::
  () ->
  () ->
  () ->
  (AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  [AgdaAny] ->
  [AgdaAny] ->
  [AgdaAny] ->
  T_Weave_56 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_foldl'45'weave_224 = erased
-- Once.LinCore.Events.FreeMonoid.Along
d_Along_256 ::
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny) -> [AgdaAny] -> AgdaAny -> ()
d_Along_256 = erased
-- Once.LinCore.Events.FreeMonoid._.Along-++
d_Along'45''43''43'_292 ::
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] -> [AgdaAny] -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_Along'45''43''43'_292 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7 v8
  = du_Along'45''43''43'_292 v4 v7 v8
du_Along'45''43''43'_292 ::
  [AgdaAny] -> AgdaAny -> AgdaAny -> AgdaAny
du_Along'45''43''43'_292 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                    (coe du_Along'45''43''43'_292 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FreeMonoid._.Along-≼
d_Along'45''8828'_320 ::
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  [AgdaAny] -> AgdaAny -> T__'8828'__18 -> AgdaAny -> AgdaAny
d_Along'45''8828'_320 ~v0 ~v1 ~v2 ~v3 v4 v5 ~v6 v7 v8
  = du_Along'45''8828'_320 v4 v5 v7 v8
du_Along'45''8828'_320 ::
  [AgdaAny] -> [AgdaAny] -> T__'8828'__18 -> AgdaAny -> AgdaAny
du_Along'45''8828'_320 v0 v1 v2 v3
  = case coe v2 of
      C_'91''93''8828'_24 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_'8759''8828'_32 v7
        -> case coe v0 of
             (:) v8 v9
               -> case coe v1 of
                    (:) v10 v11
                      -> case coe v3 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v12 v13
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v12)
                                  (coe du_Along'45''8828'_320 (coe v9) (coe v11) (coe v7) (coe v13))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FreeMonoid._.Along-weave
d_Along'45'weave_346 ::
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  () ->
  (AgdaAny -> AgdaAny) ->
  (AgdaAny ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  [AgdaAny] ->
  [AgdaAny] -> T_Weave_56 -> AgdaAny -> AgdaAny -> AgdaAny
d_Along'45'weave_346 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 v11
                     v12 v13
  = du_Along'45'weave_346 v3 v7 v8 v9 v10 v11 v12 v13
du_Along'45'weave_346 ::
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  [AgdaAny] ->
  [AgdaAny] -> T_Weave_56 -> AgdaAny -> AgdaAny -> AgdaAny
du_Along'45'weave_346 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v5 of
      C_w'45''91''93'_64 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_w'45'run_74 v12
        -> case coe v2 of
             (:) v13 v14
               -> case coe v4 of
                    (:) v15 v16
                      -> case coe v7 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v17 v18
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v17)
                                  (coe
                                     du_Along'45'weave_346 (coe v0) (coe v1) (coe v14) (coe v3)
                                     (coe v16) (coe v12) (coe v0 v6 v13) (coe v18))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_w'45'tmp_84 v12
        -> case coe v3 of
             (:) v13 v14
               -> case coe v4 of
                    (:) v15 v16
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1 v6 v13)
                           (coe
                              du_Along'45'weave_346 (coe v0) (coe v1) (coe v2) (coe v14)
                              (coe v16) (coe v12) (coe v6) (coe v7))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FreeMonoid._.Along-pres
d_Along'45'pres_398 ::
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_Along'45'pres_398 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8 v9 v10 v11
  = du_Along'45'pres_398 v3 v5 v6 v7 v8 v9 v10 v11
du_Along'45'pres_398 ::
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
du_Along'45'pres_398 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v3 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      (:) v8 v9
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe v1 v8 v4 v5 v6 v10)
                    (coe
                       du_Along'45'pres_398 (coe v0) (coe v1) (coe v2) (coe v9)
                       (coe v0 v4 v8) (coe v0 v5 v8) (coe v2 v8 v4 v5 v6) (coe v11))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FreeMonoid._.Along-all
d_Along'45'all_438 ::
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny -> AgdaAny
d_Along'45'all_438 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 v7 v8 v9
  = du_Along'45'all_438 v5 v7 v8 v9
du_Along'45'all_438 ::
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny -> AgdaAny
du_Along'45'all_438 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v6 v7
        -> case coe v1 of
             (:) v8 v9
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0 v8 v6 v3)
                    (coe du_Along'45'all_438 (coe v0) (coe v9) (coe v7) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FreeMonoid.foldl-pres
d_foldl'45'pres_472 ::
  () ->
  () ->
  (AgdaAny -> AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_foldl'45'pres_472 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_foldl'45'pres_472 v3 v4 v5 v6 v7 v8
du_foldl'45'pres_472 ::
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny) ->
  [AgdaAny] -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
du_foldl'45'pres_472 v0 v1 v2 v3 v4 v5
  = case coe v2 of
      [] -> coe v5
      (:) v6 v7
        -> coe
             du_foldl'45'pres_472 (coe v0) (coe v1) (coe v7) (coe v0 v3 v6)
             (coe v0 v4 v6) (coe v1 v6 v3 v4 v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FreeMonoid.foldl-all
d_foldl'45'all_506 ::
  () ->
  () ->
  (AgdaAny -> ()) ->
  (AgdaAny -> AgdaAny -> AgdaAny) ->
  (AgdaAny ->
   AgdaAny ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_foldl'45'all_506 = erased
-- Once.LinCore.Events.FreeMonoid.cmap-All
d_cmap'45'All_536 ::
  () ->
  () ->
  (AgdaAny -> ()) ->
  (AgdaAny -> [AgdaAny]) ->
  (AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_cmap'45'All_536 ~v0 ~v1 ~v2 v3 v4 v5
  = du_cmap'45'All_536 v3 v4 v5
du_cmap'45'All_536 ::
  (AgdaAny -> [AgdaAny]) ->
  (AgdaAny -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44) ->
  [AgdaAny] -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_cmap'45'All_536 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.Properties.du_'43''43''8314'_580
             (coe v0 v3) (coe v1 v3)
             (coe du_cmap'45'All_536 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FreeMonoid.w-++
d_w'45''43''43'_564 ::
  () ->
  () ->
  (AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  [AgdaAny] ->
  [AgdaAny] ->
  [AgdaAny] ->
  [AgdaAny] -> [AgdaAny] -> T_Weave_56 -> T_Weave_56 -> T_Weave_56
d_w'45''43''43'_564 ~v0 ~v1 ~v2 v3 v4 v5 ~v6 ~v7 ~v8 v9 v10
  = du_w'45''43''43'_564 v3 v4 v5 v9 v10
du_w'45''43''43'_564 ::
  [AgdaAny] ->
  [AgdaAny] -> [AgdaAny] -> T_Weave_56 -> T_Weave_56 -> T_Weave_56
du_w'45''43''43'_564 v0 v1 v2 v3 v4
  = case coe v3 of
      C_w'45''91''93'_64 -> coe v4
      C_w'45'run_74 v9
        -> case coe v0 of
             (:) v10 v11
               -> case coe v2 of
                    (:) v12 v13
                      -> coe
                           C_w'45'run_74
                           (coe
                              du_w'45''43''43'_564 (coe v11) (coe v1) (coe v13) (coe v9)
                              (coe v4))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_w'45'tmp_84 v9
        -> case coe v1 of
             (:) v10 v11
               -> case coe v2 of
                    (:) v12 v13
                      -> coe
                           C_w'45'tmp_84
                           (coe
                              du_w'45''43''43'_564 (coe v0) (coe v11) (coe v13) (coe v9)
                              (coe v4))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FreeMonoid.w-self
d_w'45'self_580 ::
  () -> () -> (AgdaAny -> AgdaAny) -> [AgdaAny] -> T_Weave_56
d_w'45'self_580 ~v0 ~v1 ~v2 v3 = du_w'45'self_580 v3
du_w'45'self_580 :: [AgdaAny] -> T_Weave_56
du_w'45'self_580 v0
  = case coe v0 of
      [] -> coe C_w'45''91''93'_64
      (:) v1 v2 -> coe C_w'45'run_74 (coe du_w'45'self_580 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FreeMonoid.≼-trans
d_'8828''45'trans_592 ::
  () ->
  [AgdaAny] ->
  [AgdaAny] ->
  [AgdaAny] -> T__'8828'__18 -> T__'8828'__18 -> T__'8828'__18
d_'8828''45'trans_592 ~v0 v1 v2 v3 v4 v5
  = du_'8828''45'trans_592 v1 v2 v3 v4 v5
du_'8828''45'trans_592 ::
  [AgdaAny] ->
  [AgdaAny] ->
  [AgdaAny] -> T__'8828'__18 -> T__'8828'__18 -> T__'8828'__18
du_'8828''45'trans_592 v0 v1 v2 v3 v4
  = case coe v3 of
      C_'91''93''8828'_24 -> coe C_'91''93''8828'_24
      C_'8759''8828'_32 v8
        -> case coe v0 of
             (:) v9 v10
               -> case coe v1 of
                    (:) v11 v12
                      -> case coe v4 of
                           C_'8759''8828'_32 v16
                             -> case coe v2 of
                                  (:) v17 v18
                                    -> coe
                                         C_'8759''8828'_32
                                         (coe
                                            du_'8828''45'trans_592 (coe v10) (coe v12) (coe v18)
                                            (coe v8) (coe v16))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FreeMonoid.≼-refl
d_'8828''45'refl_600 :: () -> [AgdaAny] -> T__'8828'__18
d_'8828''45'refl_600 ~v0 v1 = du_'8828''45'refl_600 v1
du_'8828''45'refl_600 :: [AgdaAny] -> T__'8828'__18
du_'8828''45'refl_600 v0
  = case coe v0 of
      [] -> coe C_'91''93''8828'_24
      (:) v1 v2
        -> coe C_'8759''8828'_32 (coe du_'8828''45'refl_600 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Events.FreeMonoid.weave-pre
d_weave'45'pre_620 ::
  () ->
  () ->
  (AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  [AgdaAny] ->
  [AgdaAny] ->
  [AgdaAny] ->
  T_Weave_56 ->
  T__'8828'__18 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_weave'45'pre_620 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_weave'45'pre_620 v2 v3 v4 v5 v6 v7 v8
du_weave'45'pre_620 ::
  (AgdaAny -> AgdaAny) ->
  [AgdaAny] ->
  [AgdaAny] ->
  [AgdaAny] ->
  [AgdaAny] ->
  T_Weave_56 ->
  T__'8828'__18 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_weave'45'pre_620 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      C_w'45''91''93'_64
        -> coe
             seq (coe v6)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                      (coe C_'91''93''8828'_24))))
      C_w'45'run_74 v11
        -> case coe v1 of
             (:) v12 v13
               -> case coe v3 of
                    (:) v14 v15
                      -> case coe v6 of
                           C_'91''93''8828'_24
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                        (coe C_w'45''91''93'_64) (coe C_'91''93''8828'_24)))
                           C_'8759''8828'_32 v19
                             -> case coe v4 of
                                  (:) v20 v21
                                    -> coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                            (coe
                                               du_weave'45'pre_620 (coe v0) (coe v13) (coe v2)
                                               (coe v15) (coe v21) (coe v11) (coe v19)))
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                               (coe v12)
                                               (coe
                                                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                  (coe
                                                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                     (coe
                                                        du_weave'45'pre_620 (coe v0) (coe v13)
                                                        (coe v2) (coe v15) (coe v21) (coe v11)
                                                        (coe v19)))))
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                               (coe
                                                  C_w'45'run_74
                                                  (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                                     (coe
                                                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                           (coe
                                                              du_weave'45'pre_620 (coe v0) (coe v13)
                                                              (coe v2) (coe v15) (coe v21) (coe v11)
                                                              (coe v19))))))
                                               (coe
                                                  C_'8759''8828'_32
                                                  (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                     (coe
                                                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                        (coe
                                                           MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                                           (coe
                                                              du_weave'45'pre_620 (coe v0) (coe v13)
                                                              (coe v2) (coe v15) (coe v21) (coe v11)
                                                              (coe v19))))))))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_w'45'tmp_84 v11
        -> case coe v2 of
             (:) v12 v13
               -> case coe v3 of
                    (:) v14 v15
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v12)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe
                                    du_weave'45'pre_620 (coe v0) (coe v1) (coe v13) (coe v15)
                                    (coe v4) (coe v11) (coe v6))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v12)
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                       (coe
                                          du_weave'45'pre_620 (coe v0) (coe v1) (coe v13) (coe v15)
                                          (coe v4) (coe v11) (coe v6)))))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                 (coe
                                    C_w'45'tmp_84
                                    (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                             (coe
                                                du_weave'45'pre_620 (coe v0) (coe v1) (coe v13)
                                                (coe v15) (coe v4) (coe v11) (coe v6))))))
                                 (coe
                                    C_'8759''8828'_32
                                    (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                             (coe
                                                du_weave'45'pre_620 (coe v0) (coe v1) (coe v13)
                                                (coe v15) (coe v4) (coe v11) (coe v6))))))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
