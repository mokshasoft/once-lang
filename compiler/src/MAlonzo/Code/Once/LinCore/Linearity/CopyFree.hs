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

module MAlonzo.Code.Once.LinCore.Linearity.CopyFree where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.Linearity.CopyFree._.Body
d_Body_34 a0 a1 a2 = ()
-- Once.LinCore.Linearity.CopyFree._.Defs
d_Defs_44 a0 a1 = ()
-- Once.LinCore.Linearity.CopyFree._.Kd
d_Kd_62 a0 = ()
-- Once.LinCore.Linearity.CopyFree._.LF
d_LF_70 a0 = ()
-- Once.LinCore.Linearity.CopyFree._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.Linearity.CopyFree._.Own
d_Own_96 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.Linearity.CopyFree._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Linearity.CopyFree._.hasId
d_hasId_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_hasId_176 ~v0 = du_hasId_176
du_hasId_176 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_hasId_176
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_hasId_1732
-- Once.LinCore.Linearity.CopyFree._.mapNu
d_mapNu_350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_mapNu_350 ~v0 = du_mapNu_350
du_mapNu_350 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_mapNu_350 v0 v1 v2 v3
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_mapNu_1690 v1 v2
-- Once.LinCore.Linearity.CopyFree._.obsT
d_obsT_372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_obsT_372 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_obsT_1948 (coe v0)
-- Once.LinCore.Linearity.CopyFree._.ownT
d_ownT_392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2040 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_ownT_392 ~v0 = du_ownT_392
du_ownT_392 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2040 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_ownT_392 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.du_ownT_2200 v1 v2 v3 v4 v5
-- Once.LinCore.Linearity.CopyFree._.ownω
d_ownω_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_ownω_396 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_ownω_2434 (coe v0)
-- Once.LinCore.Linearity.CopyFree._.strL
d_strL_410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_strL_410 ~v0 = du_strL_410
du_strL_410 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_strL_410 v0 v1 v2 v3
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_strL_1640 v1 v2 v3
-- Once.LinCore.Linearity.CopyFree._.strO
d_strO_412 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_strO_412 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_strO_1872 (coe v0)
-- Once.LinCore.Linearity.CopyFree._.strP
d_strP_414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_strP_414 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_strP_1884 (coe v0)
-- Once.LinCore.Linearity.CopyFree.cells
d_cells_762 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_cells_762 ~v0 v1 = du_cells_762 v1
du_cells_762 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
du_cells_762 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe du_cells_762 (coe v1)) (coe du_cells_762 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe du_cells_762 (coe v1)) (coe du_cells_762 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Ct_190 v1 v2
        -> coe du_cells_762 (coe v2)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v1 v2 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.CopyFree.NC
d_NC_774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_NC_774 = erased
-- Once.LinCore.Linearity.CopyFree.coCopies
d_coCopies_778 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
d_coCopies_778 ~v0 v1 = du_coCopies_778 v1
du_coCopies_778 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Bool
du_coCopies_778 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe du_coCopies_778 (coe v1)) (coe du_coCopies_778 (coe v2))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_hasId_1732 (coe v2))
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_hasId_1732 (coe v1))
                (coe du_coCopies_778 (coe v2)))
             (coe du_coCopies_778 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.CopyFree._.CF
d_CF_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_CF_806 = erased
-- Once.LinCore.Linearity.CopyFree._.CFB
d_CFB_866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2494 -> ()
d_CFB_866 = erased
-- Once.LinCore.Linearity.CopyFree._.CFD
d_CFD_874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2522 -> ()
d_CFD_874 = erased
-- Once.LinCore.Linearity.CopyFree.T-∧
d_T'45''8743'_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> Bool -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_T'45''8743'_884 ~v0 v1 v2 ~v3 = du_T'45''8743'_884 v1 v2
du_T'45''8743'_884 ::
  Bool -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_T'45''8743'_884 v0 v1
  = coe
      seq (coe v0)
      (coe
         seq (coe v1)
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
            (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
            (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
-- Once.LinCore.Linearity.CopyFree.not-∨ʳ
d_not'45''8744''691'_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> Bool -> AgdaAny -> AgdaAny
d_not'45''8744''691'_890 ~v0 v1 v2 ~v3
  = du_not'45''8744''691'_890 v1 v2
du_not'45''8744''691'_890 :: Bool -> Bool -> AgdaAny
du_not'45''8744''691'_890 v0 v1
  = coe
      seq (coe v0)
      (coe seq (coe v1) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
-- Once.LinCore.Linearity.CopyFree.not-∨ˡ
d_not'45''8744''737'_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool -> Bool -> AgdaAny -> AgdaAny
d_not'45''8744''737'_896 ~v0 v1 v2 ~v3
  = du_not'45''8744''737'_896 v1 v2
du_not'45''8744''737'_896 :: Bool -> Bool -> AgdaAny
du_not'45''8744''737'_896 v0 v1
  = coe
      seq (coe v0)
      (coe seq (coe v1) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
-- Once.LinCore.Linearity.CopyFree._.cf-own
d_cf'45'own_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2040 ->
  AgdaAny -> AgdaAny
d_cf'45'own_916 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_cf'45'own_916 v3 v4 v5 v6 v7 v8
du_cf'45'own_916 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Own_2040 ->
  AgdaAny -> AgdaAny
du_cf'45'own_916 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'bg_2052
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
             (coe v5)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'ev_2060
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'fst_2072 v11
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> case coe v3 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v18
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              du_cf'45'own_916 (coe v12) (coe v1) (coe v2) (coe v18) (coe v11)
                              (coe v5))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                              (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'snd_2084 v11
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
               -> case coe v3 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v18
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              du_cf'45'own_916 (coe v13) (coe v1) (coe v2) (coe v18) (coe v11)
                              (coe v5))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                              (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'split_2100 v13 v14
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
               -> case coe v3 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v18 v21 v22
                      -> case coe v21 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v27
                             -> case coe v22 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v32
                                    -> case coe v5 of
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v33 v34
                                           -> coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                (coe
                                                   du_cf'45'own_916 (coe v15) (coe v18) (coe v2)
                                                   (coe v27) (coe v13) (coe v33))
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                      (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                      (coe
                                                         du_cf'45'own_916 (coe v16) (coe v1)
                                                         (coe v18) (coe v32) (coe v14) (coe v34)))
                                                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'case_2114 v12 v13
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v14 v15
               -> case coe v3 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v20 v21
                      -> case coe v5 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v22 v23
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                     (coe
                                        du_cf'45'own_916 (coe v0) (coe v14) (coe v2) (coe v20)
                                        (coe v12) (coe v22))
                                     (coe
                                        du_cf'45'own_916 (coe v0) (coe v15) (coe v2) (coe v21)
                                        (coe v13) (coe v23)))
                                  (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'fork_2136 v16 v17
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v18 v19
               -> case coe v2 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v20 v21
                      -> case coe v3 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v23 v26 v27
                             -> case coe v23 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v28 v29
                                    -> case coe v26 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v35 v36
                                           -> case coe v35 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v41
                                                  -> case coe v36 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v46
                                                         -> case coe v5 of
                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v47 v48
                                                                -> case coe v47 of
                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v49 v50
                                                                       -> coe
                                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                            (coe
                                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                               (coe
                                                                                  du_cf'45'own_916
                                                                                  (coe v18)
                                                                                  (coe v28)
                                                                                  (coe v20)
                                                                                  (coe v41)
                                                                                  (coe v16)
                                                                                  (coe v49))
                                                                               (coe
                                                                                  du_cf'45'own_916
                                                                                  (coe v19)
                                                                                  (coe v29)
                                                                                  (coe v21)
                                                                                  (coe v46)
                                                                                  (coe v17)
                                                                                  (coe v50)))
                                                                            (coe
                                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                               (coe
                                                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                  (coe
                                                                                     MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                                  (coe
                                                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                     (coe
                                                                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                        (coe
                                                                                           MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                                        (coe
                                                                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                           (coe
                                                                                              MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                                           (coe
                                                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                              (coe
                                                                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                                                                                 (coe
                                                                                                    MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                                                                                              (coe
                                                                                                 MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))))
                                                                                     (coe
                                                                                        MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
                                                                               (coe v48))
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'lift_2150 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v14 v17 v18
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v19 v20
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v19)
                           (coe
                              du_cf'45'own_916 (coe v0) (coe v1) (coe v14) (coe v18) (coe v12)
                              (coe v20))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_o'45'pre_2164 v12
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v14 v17 v18
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v19 v20
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              du_cf'45'own_916 (coe v0) (coe v14) (coe v2) (coe v17) (coe v12)
                              (coe v19))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v20))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.CopyFree._.cf-ownω
d_cf'45'ownω_978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny -> AgdaAny
d_cf'45'ownω_978 v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_cf'45'ownω_978 v0 v2 v3 v4 v5 v6 v7
du_cf'45'ownω_978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny -> AgdaAny
du_cf'45'ownω_978 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_cf'45'own_916 (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.d_ownOf_2376 (coe v0)
         (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
      (coe v6)
-- Once.LinCore.Linearity.CopyFree._.cf-cin
d_cf'45'cin_994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cf'45'cin_994 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8
  = du_cf'45'cin_994 v7 v8
du_cf'45'cin_994 ::
  AgdaAny -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cf'45'cin_994 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
            (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
-- Once.LinCore.Linearity.CopyFree._.cf-strL
d_cf'45'strL_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  AgdaAny -> AgdaAny
d_cf'45'strL_1010 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6
  = du_cf'45'strL_1010 v4
du_cf'45'strL_1010 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> AgdaAny
du_cf'45'strL_1010 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v1
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v1
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe du_cf'45'strL_1010 (coe v1)))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe du_cf'45'strL_1010 (coe v2)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_cf'45'strL_1010 (coe v1)) (coe du_cf'45'strL_1010 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.CopyFree._.cf-strO
d_cf'45'strO_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  AgdaAny -> AgdaAny
d_cf'45'strO_1072 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe
                      d_cf'45'strO_1072 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
                      (coe v5)
                      (coe
                         du_not'45''8744''737'_896 (coe du_coCopies_778 (coe v7))
                         (coe du_coCopies_778 (coe v8)))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe
                      d_cf'45'strO_1072 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8)
                      (coe v5)
                      (coe
                         du_not'45''8744''691'_890 (coe du_coCopies_778 (coe v7))
                         (coe du_coCopies_778 (coe v8))))))
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v7 v8
        -> coe
             du_cf'45'strP_1086 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
             (coe v8) (coe v5)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_hasId_1732 (coe v8))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.CopyFree._.cf-strP
d_cf'45'strP_1086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny -> AgdaAny
d_cf'45'strP_1086 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9
  = du_cf'45'strP_1086 v0 v1 v2 v3 v4 v5 v6 v7 v9
du_cf'45'strP_1086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  Bool -> AgdaAny -> AgdaAny
du_cf'45'strP_1086 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = if coe v7
      then coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe
                   d_cf'45'strO_1072 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
                   (coe v6)
                   (coe
                      du_not'45''8744''691'_890
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_hasId_1732 (coe v4))
                      (coe du_coCopies_778 (coe v5)))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                      (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                      (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                      (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                         (coe du_cf'45'strL_1010 (coe v4))
                         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))))
      else coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   d_cf'45'strO_1072 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v6) (coe v8))
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe du_cf'45'strL_1010 (coe v5))))
-- Once.LinCore.Linearity.CopyFree._.cf-mapNu
d_cf'45'mapNu_1176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  AgdaAny -> AgdaAny
d_cf'45'mapNu_1176 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6
  = du_cf'45'mapNu_1176 v4 v6
du_cf'45'mapNu_1176 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  AgdaAny -> AgdaAny
du_cf'45'mapNu_1176 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138 -> coe v1
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v2
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v2
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe du_cf'45'mapNu_1176 (coe v2) (coe v1)))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe du_cf'45'mapNu_1176 (coe v3) (coe v1)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_cf'45'mapNu_1176 (coe v2) (coe v1))
             (coe du_cf'45'mapNu_1176 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Linearity.CopyFree._.cf-obsT
d_cf'45'obsT_1238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cf'45'obsT_1238 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_cf'45'mapNu_1176 (coe v3) (coe v5))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            d_cf'45'strO_1072 (coe v0) (coe v1) (coe v2) (coe v3) (coe v3)
            (coe v4) (coe v5))
         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
