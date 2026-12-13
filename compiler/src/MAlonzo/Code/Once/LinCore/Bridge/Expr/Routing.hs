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

module MAlonzo.Code.Once.LinCore.Bridge.Expr.Routing where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Linearity.CopyFree
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.Bridge.Expr.Routing._.Blk
d_Blk_34 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.Bridge.Expr.Routing._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.Bridge.Expr.Routing._.Tm
d_Tm_108 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Bridge.Expr.Routing._.⟦_⟧
d_'10214'_'10215'_440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_'10214'_'10215'_440 = erased
-- Once.LinCore.Bridge.Expr.Routing._.CF
d_CF_762 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_CF_762 = erased
-- Once.LinCore.Bridge.Expr.Routing.Rw
d_Rw_774 a0 a1 a2 a3 = ()
data T_Rw_774
  = C_rid_780 |
    C__'8728'r__788 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                    T_Rw_774 T_Rw_774 |
    C__'8855'r__798 T_Rw_774 T_Rw_774 | C_rρ_802 | C_rρ'8315'_806 |
    C_rul_810 | C_rul'8315'_814 | C_rassoc_822 | C_rassoc'8315'_830 |
    C_rswap_836 | C_rdrop_840 | C_rdup_844 AgdaAny
-- Once.LinCore.Bridge.Expr.Routing.Mv
d_Mv_846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_Mv_846 = erased
-- Once.LinCore.Bridge.Expr.Routing.⟦_⟧ʳ
d_'10214'_'10215''691'_858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Rw_774 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_'10214'_'10215''691'_858 ~v0 ~v1 ~v2 ~v3 v4 v5 v6
  = du_'10214'_'10215''691'_858 v4 v5 v6
du_'10214'_'10215''691'_858 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Rw_774 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_'10214'_'10215''691'_858 v0 v1 v2
  = case coe v2 of
      C_rid_780 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
      C__'8728'r__788 v4 v6 v7
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v4
             (coe du_'10214'_'10215''691'_858 (coe v4) (coe v1) (coe v6))
             (coe du_'10214'_'10215''691'_858 (coe v0) (coe v4) (coe v7))
      C__'8855'r__798 v7 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
                           (coe du_'10214'_'10215''691'_858 (coe v9) (coe v11) (coe v7))
                           (coe du_'10214'_'10215''691'_858 (coe v10) (coe v12) (coe v8))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_rρ_802 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
      C_rρ'8315'_806
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
      C_rul_810 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
      C_rul'8315'_814
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
      C_rassoc_822
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
      C_rassoc'8315'_830
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
      C_rswap_836
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
      C_rdrop_840 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
      C_rdup_844 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_dup_926
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.Routing.k-rt
d_k'45'rt_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Rw_774 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'rt_880 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_k'45'rt_880 v4 v5 v6
du_k'45'rt_880 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Rw_774 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'rt_880 v0 v1 v2
  = case coe v2 of
      C_rid_780
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220
      C__'8728'r__788 v4 v6 v7
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
             (coe du_k'45'rt_880 (coe v4) (coe v1) (coe v6))
             (coe du_k'45'rt_880 (coe v0) (coe v4) (coe v7))
      C__'8855'r__798 v7 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
                           (coe du_k'45'rt_880 (coe v9) (coe v11) (coe v7))
                           (coe du_k'45'rt_880 (coe v10) (coe v12) (coe v8))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_rρ_802 -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'ρ_1256
      C_rρ'8315'_806
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'ρ'8315'_1262
      C_rul_810
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268
      C_rul'8315'_814
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274
      C_rassoc_822
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'assoc_1284
      C_rassoc'8315'_830
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'assoc'8315'_1294
      C_rswap_836
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'swap_1302
      C_rdrop_840
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314
      C_rdup_844 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'dup_1308
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.Routing.⟦_⟧ᵛ
d_'10214'_'10215''7515'_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Rw_774 -> AgdaAny -> AgdaAny
d_'10214'_'10215''7515'_896 ~v0 ~v1 v2 v3 v4 v5
  = du_'10214'_'10215''7515'_896 v2 v3 v4 v5
du_'10214'_'10215''7515'_896 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Rw_774 -> AgdaAny -> AgdaAny
du_'10214'_'10215''7515'_896 v0 v1 v2 v3
  = case coe v2 of
      C_rid_780 -> coe v3
      C__'8728'r__788 v5 v7 v8
        -> coe
             du_'10214'_'10215''7515'_896 (coe v5) (coe v1) (coe v7)
             (coe
                du_'10214'_'10215''7515'_896 (coe v0) (coe v5) (coe v8) (coe v3))
      C__'8855'r__798 v8 v9
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              du_'10214'_'10215''7515'_896 (coe v10) (coe v12) (coe v8)
                              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3)))
                           (coe
                              du_'10214'_'10215''7515'_896 (coe v11) (coe v13) (coe v9)
                              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_rρ_802 -> coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3)
      C_rρ'8315'_806
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      C_rul_810 -> coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3)
      C_rul'8315'_814
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v3)
      C_rassoc_822
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3)))
      C_rassoc'8315'_830
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3)))
      C_rswap_836
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))
             (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
      C_rdrop_840 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rdup_844 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.Routing.cpC
d_cpC_936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> T_Rw_774 -> Bool
d_cpC_936 ~v0 ~v1 v2 v3 v4 = du_cpC_936 v2 v3 v4
du_cpC_936 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> T_Rw_774 -> Bool
du_cpC_936 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v2 of
         C__'8728'r__788 v5 v7 v8
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                (coe du_cpC_936 (coe v5) (coe v1) (coe v7))
                (coe du_cpC_936 (coe v0) (coe v5) (coe v8))
         C__'8855'r__798 v8 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                              (coe du_cpC_936 (coe v10) (coe v12) (coe v8))
                              (coe du_cpC_936 (coe v11) (coe v13) (coe v9))
                       _ -> coe v3
                _ -> coe v3
         C_rdup_844 v5
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v6 v7
                  -> coe
                       MAlonzo.Code.Once.LinCore.Linearity.CopyFree.du_cells_758 (coe v0)
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.Bridge.Expr.Routing._.cf-rt
d_cf'45'rt_966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Rw_774 -> AgdaAny -> AgdaAny
d_cf'45'rt_966 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_cf'45'rt_966 v5 v6 v7 v8
du_cf'45'rt_966 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Rw_774 -> AgdaAny -> AgdaAny
du_cf'45'rt_966 v0 v1 v2 v3
  = case coe v2 of
      C_rid_780 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C__'8728'r__788 v5 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_cf'45'rt_966 (coe v5) (coe v1) (coe v7)
                (coe
                   MAlonzo.Code.Once.LinCore.Linearity.CopyFree.du_not'45''8744''737'_892
                   (coe du_cpC_936 (coe v5) (coe v1) (coe v7))
                   (coe du_cpC_936 (coe v0) (coe v5) (coe v8))))
             (coe
                du_cf'45'rt_966 (coe v0) (coe v5) (coe v8)
                (coe
                   MAlonzo.Code.Once.LinCore.Linearity.CopyFree.du_not'45''8744''691'_886
                   (coe du_cpC_936 (coe v5) (coe v1) (coe v7))
                   (coe du_cpC_936 (coe v0) (coe v5) (coe v8))))
      C__'8855'r__798 v8 v9
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              du_cf'45'rt_966 (coe v10) (coe v12) (coe v8)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Linearity.CopyFree.du_not'45''8744''737'_892
                                 (coe du_cpC_936 (coe v10) (coe v12) (coe v8))
                                 (coe du_cpC_936 (coe v11) (coe v13) (coe v9))))
                           (coe
                              du_cf'45'rt_966 (coe v11) (coe v13) (coe v9)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Linearity.CopyFree.du_not'45''8744''691'_886
                                 (coe du_cpC_936 (coe v10) (coe v12) (coe v8))
                                 (coe du_cpC_936 (coe v11) (coe v13) (coe v9))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_rρ_802 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rρ'8315'_806 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rul_810 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rul'8315'_814 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rassoc_822 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rassoc'8315'_830 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rswap_836 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rdrop_840 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rdup_844 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.Expr.Routing._.cf-mv
d_cf'45'mv_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Rw_774 -> AgdaAny
d_cf'45'mv_1010 ~v0 ~v1 ~v2 ~v3 v4 v5 v6
  = du_cf'45'mv_1010 v4 v5 v6
du_cf'45'mv_1010 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Rw_774 -> AgdaAny
du_cf'45'mv_1010 v0 v1 v2
  = case coe v2 of
      C_rid_780 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C__'8728'r__788 v4 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_cf'45'mv_1010 (coe v4) (coe v1) (coe v6))
             (coe du_cf'45'mv_1010 (coe v0) (coe v4) (coe v7))
      C__'8855'r__798 v7 v8
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
               -> case coe v1 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe du_cf'45'mv_1010 (coe v9) (coe v11) (coe v7))
                           (coe du_cf'45'mv_1010 (coe v10) (coe v12) (coe v8))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      C_rρ_802 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rρ'8315'_806 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rul_810 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rul'8315'_814 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rassoc_822 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rassoc'8315'_830 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rswap_836 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      C_rdrop_840 -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      _ -> MAlonzo.RTE.mazUnreachableError
